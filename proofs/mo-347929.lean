import OMAStatements.S_mo_347929
import Mathlib

-- Problem: mo-347929
-- Upstream: https://mathoverflow.net/questions/347929
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_347929.main := by
  intro X Y Z _ _ _ _ f g a b c d hf hi hg hj
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have bound : ∀ {U V : Type} [MetricSpace U] [MetricSpace V]
      (e : U ≃ V) (r s : NNReal), LipschitzWith r e → LipschitzWith s e.symm →
      ∀ u v : U, u ≠ v → 1 ≤ (r : ℝ) * s := by
    intro U V _ _ e r s hr hs u v huv
    have h := (hs.comp hr).dist_le_mul u v
    simp only [Function.comp_apply, Equiv.symm_apply_apply, NNReal.coe_mul] at h
    apply le_of_mul_le_mul_right _ (dist_pos.mpr huv)
    rwa [one_mul, mul_comm (r : ℝ)]
  have hab := bound f a b hf hi x y hxy
  have hcd := bound g c d hg hj _ _ (f.injective.ne hxy)
  have ha : 0 < (a : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hab) b.coe_nonneg
  have hc : 0 < (c : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le hcd) d.coe_nonneg
  have hm : 1 ≤ max (a : ℝ) (b : ℝ) := by
    by_contra! h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
    have ht := mul_lt_mul_of_pos_right h₁ (show 0 < (b : ℝ) from pos_of_mul_pos_right (zero_lt_one.trans_le hab) ha.le)
    rw [one_mul] at ht
    exact (not_lt_of_ge hab) (ht.trans h₂)
  refine ⟨hab, Real.log_nonneg hm, hg.comp hf, hi.comp hj, ?_⟩
  rw [← Real.log_mul (zero_lt_one.trans_le hm).ne' (lt_max_of_lt_left hc).ne',
    NNReal.coe_mul, NNReal.coe_mul]
  apply Real.log_le_log (lt_max_of_lt_left (mul_pos hc ha))
  rw [mul_comm (c : ℝ)]
  exact max_le
    (mul_le_mul (le_max_left _ _) (le_max_left _ _) hc.le (ha.le.trans (le_max_left _ _)))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) d.coe_nonneg (ha.le.trans (le_max_left _ _)))
