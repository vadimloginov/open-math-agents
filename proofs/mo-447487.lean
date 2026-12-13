import OMAStatements.S_mo_447487
import Mathlib

-- Problem: mo-447487
-- Upstream: https://mathoverflow.net/questions/447487
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_447487.main := by
  intro V _ _ G _ d hd
  constructor
  · funext v
    simp [hd v]
  intro μ x hx he
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hx
  change x w ≠ 0 at hw
  obtain ⟨v, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |x i|)
    ⟨w, Finset.mem_univ w⟩
  have hv : 0 < |x v| := (abs_pos.mpr hw).trans_le (hmax w (Finset.mem_univ w))
  apply le_of_mul_le_mul_right _ hv
  have hev := congrFun he v
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hev
  calc
    |μ| * |x v| = |∑ u ∈ G.neighborFinset v, x u| := by rw [hev, abs_mul]
    _ ≤ ∑ u ∈ G.neighborFinset v, |x u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ G.neighborFinset v, |x v| :=
      Finset.sum_le_sum fun u _ => hmax u (Finset.mem_univ u)
    _ = (d : ℝ) * |x v| := by simp [hd v]
