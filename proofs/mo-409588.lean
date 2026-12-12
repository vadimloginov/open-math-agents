import OMAStatements.S_mo_409588
import Mathlib

-- Problem: mo-409588
-- Upstream: https://mathoverflow.net/questions/409588
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_409588 Complex Real

theorem OMA.solution : type_of% @OMA.S_mo_409588.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    simp [irrFlow]
  · intro s t p
    simp [irrFlow, mul_add, Complex.exp_add, mul_assoc]
  let S := Set.range (fun t : ℝ => irrFlow t (1, 1))
  have hn : ((1 : ℂ), (-1 : ℂ)) ∉ S := by
    rintro ⟨t, ht⟩
    simp only [irrFlow, mul_one, Prod.mk.injEq] at ht
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp ht.1
    have h := congrArg Complex.im hm
    simp at h
    have hw := ht.2
    rw [← Complex.exp_pi_mul_I] at hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hw
    have k := congrArg Complex.im hn
    simp at k
    by_cases hz : m = 0
    · simp [hz] at h
      norm_num [h] at ht
    apply (irrational_sqrt_two.mul_intCast (m := 2 * m) (by omega)).ne_int (1 + 2 * n)
    push_cast
    apply mul_right_cancel₀ Real.pi_ne_zero
    rw [h] at k
    linarith
  have hc : ((1 : ℂ), (-1 : ℂ)) ∈ closure S := by
    let A : Set ℝ := AddSubgroup.closure {Real.sqrt 2, (1 : ℝ)}
    have hd : Dense A := dense_addSubgroupClosure_pair_iff.mpr (by simpa using irrational_sqrt_two)
    let f : ℝ → ℂ × ℂ := fun x => (1, Complex.exp (x * (2 * Real.pi * I)))
    have hf : Continuous f := by unfold f; fun_prop
    have hs : f '' A ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.mp hx
      refine ⟨m * (2 * Real.pi), ?_⟩
      simp only [irrFlow, f, mul_one, zsmul_eq_mul, ofReal_mul, ofReal_intCast,
        ofReal_ofNat, Prod.mk.injEq]
      constructor
      · apply Complex.exp_eq_one_iff.mpr
        exact ⟨m, by ring⟩
      · apply Complex.exp_eq_exp_iff_exists_int.mpr
        exact ⟨-n, by push_cast; ring⟩
    apply closure_mono hs
    apply image_closure_subset_closure_image hf
    refine ⟨1 / 2, hd _, ?_⟩
    simp only [f, ofReal_div, ofReal_one, ofReal_ofNat]
    rw [show (1 / 2 : ℂ) * (2 * Real.pi * I) = Real.pi * I by ring, Complex.exp_pi_mul_I]
  exact ⟨hn, hc, fun (h : IsClosed S) => hn (by rwa [h.closure_eq] at hc)⟩
