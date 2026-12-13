import OMAStatements.S_mo_234646
import Mathlib

-- Problem: mo-234646
-- Upstream: https://mathoverflow.net/questions/234646
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_234646.main := by
  intro n M h
  obtain ⟨c, hc, hM⟩ := h
  let g : ℤ → ℝ := fun z => Real.exp (-c * (z : ℝ) ^ 2)
  have hg : ∀ z, 0 ≤ g z := fun _ => Real.exp_nonneg _
  have hs : Summable g := by
    have hn : Summable (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2)) := by
      apply Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr hc)
      intro k
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
    rw [summable_int_iff_summable_nat_and_neg]
    simp only [g, Int.cast_natCast, Int.cast_neg, neg_sq]
    exact ⟨hn, hn⟩
  refine summable_of_sum_le (c := ∏ _i : Fin n, ∑' z, g z) (fun _ => Real.exp_nonneg _) ?_
  intro s
  let t := fun i : Fin n => s.image (fun x => x i)
  calc
    _ ≤ ∑ x ∈ s, ∏ i, g (x i) := by
      apply Finset.sum_le_sum
      intro x _
      simp only [g, ← Real.exp_sum]
      rw [← Finset.mul_sum, neg_mul]
      exact Real.exp_monotone (neg_le_neg (hM (fun i => (x i : ℝ))))
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, g (x i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro x hx
        exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hx
      · exact fun _ _ _ => Finset.prod_nonneg fun _ _ => hg _
    _ = ∏ i, ∑ z ∈ t i, g z := (Finset.prod_univ_sum t (fun _ z => g z)).symm
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => hg _)
      (fun i _ => hs.sum_le_tsum (t i) (fun z _ => hg z))
