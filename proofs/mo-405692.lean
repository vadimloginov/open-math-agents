import OMAStatements.S_mo_405692
import Mathlib

-- Problem: mo-405692
-- Upstream: https://mathoverflow.net/questions/405692
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_405692.main := by
  refine ⟨?_, ?_⟩
  · intro n
    induction n with
    | zero => exact ⟨3, 2, by norm_num, by norm_num⟩
    | succ n ih =>
      obtain ⟨y, z, hy, h⟩ := ih
      exact ⟨3*y+4*z, 2*y+3*z, by omega, by nlinarith⟩
  · intro D _ _ _ R _ _ ⟨u, hu, hub, h⟩
    classical
    have hC2 : (C (2 : D) : D[X]) = 2 := map_ofNat C 2
    obtain ⟨w, y, z, hw, hy, hz, h1, h2, h3, h4⟩ := h (X ^ (u.natDegree + 1)) ⟨fun i => by
        rw [coeff_X_pow]; split_ifs
        · exact (R i).one_mem
        · exact (R i).zero_mem, by simp⟩
    have h2ne : (2 : D) ≠ 0 := two_ne_zero
    have hy0 : y.natDegree = 0 := by
      by_cases hz0 : z.natDegree = 0
      · have h5 : (y ^ 2).natDegree = 0 := by
          rw [h4]
          obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hz0
          have : (2 * C c ^ 2 + 1 : D[X]) = C (2 * c ^ 2 + 1) := by simp [hC2]
          rw [this]; exact natDegree_C _
        rw [natDegree_pow] at h5
        omega
      · exfalso
        have h5 : (2 * z ^ 2 + 1 : D[X]).natDegree = 2 * z.natDegree := by
          have e : (2 * z ^ 2 : D[X]) = C 2 * z ^ 2 := by rw [hC2]
          have h6 : (2 * z ^ 2 : D[X]).natDegree = 2 * z.natDegree := by
            rw [e, natDegree_C_mul h2ne, natDegree_pow]
          rw [natDegree_add_eq_left_of_natDegree_lt, h6]
          rw [h6]; simp; omega
        have h6 : y.natDegree = z.natDegree := by
          have := congrArg natDegree h4
          rw [natDegree_pow, h5] at this
          omega
        have hd : y * derivative y + y * derivative y
            = (C 2 * z) * (C 2 * derivative z) := by
          have := congrArg derivative h4
          simp only [pow_two, derivative_mul, derivative_add, derivative_one, add_zero,
            derivative_ofNat, zero_mul, zero_add] at this
          rw [hC2]
          linear_combination this
        have hcop : IsCoprime y (C 2 * z) := ⟨y, -z, by
          rw [hC2]; linear_combination h4⟩
        have hdvd : y ∣ C 2 * derivative z := by
          apply hcop.dvd_of_dvd_mul_left
          rw [← hd]
          exact ⟨derivative y + derivative y, by ring⟩
        have hz' : derivative z ≠ 0 := fun h0 => hz0 (derivative_eq_zero.mp h0)
        have hne : C 2 * derivative z ≠ 0 := mul_ne_zero (by simp : (C (2 : D) : D[X]) ≠ 0) hz'
        have h7 := natDegree_le_of_dvd hdvd hne
        rw [natDegree_C_mul h2ne] at h7
        have h8 := natDegree_derivative_lt hz0
        omega
    have hw0 : w.natDegree = 0 := by
      by_contra hne
      have hlt : y.degree < w.degree := degree_lt_degree (by omega)
      have h5 := leadingCoeff_sub_of_degree_lt' hlt
      have h6 := hw.2
      unfold OMA.S_mo_405692.Below at h3
      rw [h5] at h3
      linarith
    have hlt : (u * (w + 1)).degree < (X ^ (u.natDegree + 1) : D[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_le_natDegree) ?_
      have h5 : (u * (w + 1)).natDegree ≤ u.natDegree + (w + 1).natDegree := natDegree_mul_le
      have h6 : (w + 1).natDegree ≤ 0 := by
        refine (natDegree_add_le _ _).trans ?_
        simp [hw0]
      exact_mod_cast (by omega : (u * (w + 1)).natDegree < u.natDegree + 1)
    have h5 := leadingCoeff_sub_of_degree_lt' hlt
    unfold OMA.S_mo_405692.Below at h1
    rw [h5] at h1
    simp at h1
    linarith [zero_lt_one (α := D)]
