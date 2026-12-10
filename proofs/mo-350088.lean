import OMAStatements.S_mo_350088
import Mathlib

-- Problem: mo-350088
-- Upstream: https://mathoverflow.net/questions/350088
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_350088

lemma erase0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
lemma erase1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

end OMA.Aux_mo_350088

theorem OMA.solution : type_of% @OMA.S_mo_350088.main := by
  refine ⟨?_, ?_⟩
  · intro n A lam ⟨v, hv0, hv⟩
    have hE : Module.End.HasEigenvalue (Matrix.toLin' A) lam :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hv), hv0⟩
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball hE
    refine ⟨k, ?_⟩
    rw [mem_closedBall_iff_norm] at hk
    exact hk
  · refine ⟨!![-4, 4; -1, 0], ⟨-2, ![2, 1], ?_, ?_⟩, ?_, ?_⟩
    · intro h
      have := congrFun h 1
      simp at this
    · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · intro lam ⟨v, hv0, hv⟩
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
      have hlam : lam = -2 := by
        have hv1 : v 1 ≠ 0 := by
          intro hz
          apply hv0
          ext i; fin_cases i
          · simp only [Fin.zero_eta, Pi.zero_apply]
            rw [hz] at h1; simpa using h1
          · simpa using hz
        have : (lam + 2) ^ 2 * v 1 = 0 := by linear_combination h0 - (4 + lam) * h1
        rcases mul_eq_zero.mp this with h | h
        · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h
          linear_combination this
        · exact absurd h hv1
      subst hlam
      simp only [OMA.S_mo_350088.gershgorinDisk, Set.mem_ofPred_eq, OMA.Aux_mo_350088.erase0,
        OMA.Aux_mo_350088.erase1, Finset.sum_singleton]
      norm_num
    · intro hsub
      have h1 : (1 : ℂ) ∈ OMA.S_mo_350088.gershgorinDisk !![-4, 4; -1, 0] 1 := by
        simp only [OMA.S_mo_350088.gershgorinDisk, Set.mem_ofPred_eq, OMA.Aux_mo_350088.erase1,
          Finset.sum_singleton]
        norm_num
      have h2 := hsub h1
      simp only [OMA.S_mo_350088.gershgorinDisk, Set.mem_ofPred_eq, OMA.Aux_mo_350088.erase0,
        Finset.sum_singleton] at h2
      norm_num at h2
