import OMAStatements.S_mo_164903
import Mathlib

-- Problem: mo-164903
-- Upstream: https://mathoverflow.net/questions/164903
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_164903 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_164903.main) := by
  intro h
  let f : ℂ → ℝ := fun z => z.re * z.im
  have hr (x : ℝ) : (x : ℂ) ∈ zeroSet f := by simp [zeroSet, f]
  have hi (x : ℝ) : (x : ℂ) * Complex.I ∈ zeroSet f := by simp [zeroSet, f]
  have hone : (1 : ℂ) ∈ zeroSet f := by simpa using hr 1
  have hc : Complex.I ∈ connectedComponentIn (zeroSet f) 1 := by
    have hu := IsPreconnected.union (s := Set.range Complex.ofReal) (t := Set.range (fun x : ℝ => (x : ℂ) * Complex.I)) (0 : ℂ) ⟨(0 : ℝ), Complex.ofReal_zero⟩
      ⟨(0 : ℝ), by simp⟩ (isPreconnected_range Complex.continuous_ofReal)
      (isPreconnected_range (Complex.continuous_ofReal.mul_const Complex.I))
    apply hu.subset_connectedComponentIn (Or.inl ⟨1, by simp⟩) _ (Or.inr ⟨1, by simp⟩)
    rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact hr x
    · exact hi x
  obtain ⟨u, v, huv, hmin⟩ := h f 1 Complex.I hone hc
  have he : maxError (zeroSet f) u v ≤ 0 := by
    by_contra! hp
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hp (show (1/2 : ℝ) < 1 by norm_num)
    have hn' : (1/2 : ℝ) ^ (n+1) < maxError (zeroSet f) u v :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn
    apply (not_le_of_gt hn')
    refine (hmin ((1-X)^(n+1)) (X^(n+1)) (by simp [Interpolates, point])).trans ?_
    apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    simp only [point, eval_pow, eval_sub, eval_one, eval_X]
    rcases le_total t (1/2) with ht2 | ht2
    · refine (Metric.infDist_le_dist_of_mem (hr ((1-t)^(n+1)))).trans ?_
      simpa [dist_eq_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht] using pow_le_pow_left₀ ht ht2 (n+1)
    · refine (Metric.infDist_le_dist_of_mem (hi (t^(n+1)))).trans ?_
      have hs := sub_nonneg.mpr ht'
      rw [dist_eq_norm, add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs _)]
      exact pow_le_pow_left₀ hs (show 1-t ≤ 1/2 by linarith) (n+1)
  have hclosed : IsClosed (zeroSet f) :=
    isClosed_eq (Complex.continuous_re.mul Complex.continuous_im) continuous_const
  have hcont : Continuous (point u v) :=
    (Complex.continuous_ofReal.comp u.continuous).add
      ((Complex.continuous_ofReal.comp v.continuous).mul_const Complex.I)
  have hz : u * v = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)).mono
    intro t ht
    have hl : Metric.infDist (point u v t) (zeroSet f) ≤ maxError (zeroSet f) u v :=
      le_csSup (isCompact_Icc.image ((Metric.continuous_infDist_pt _).comp hcont)).bddAbove
        ⟨t, ht, rfl⟩
    have hm := (hclosed.mem_iff_infDist_zero ⟨1, hone⟩).mpr
      (le_antisymm (hl.trans he) Metric.infDist_nonneg)
    change (u*v).eval t = (0 : Polynomial ℝ).eval t
    simpa [zeroSet, f, point] using hm
  rcases mul_eq_zero.mp hz with hu | hv
  · simpa [point, hu] using congrArg Complex.re huv.1
  · simpa [point, hv] using congrArg Complex.im huv.2
