import OMAStatements.S_mo_362984
import Mathlib

-- Problem: mo-362984
-- Upstream: https://mathoverflow.net/questions/362984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_362984.main := by
  intro a ha
  have level (t : ℝ) (ht : 0 < t) :
      volume {x : ℝ | t < |x| ^ (-a)} = ENNReal.ofReal (2 * t ^ (-(1 / a))) := by
    let r := t ^ (-(1 / a))
    have hn : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      simp [ae_iff]
    calc
      _ = volume (Set.Ioo (-r) r) := by
        apply measure_congr
        filter_upwards [hn] with x hx
        change (t < |x| ^ (-a)) = (-r < x ∧ x < r)
        rw [← abs_lt, ← Real.lt_rpow_inv_iff_of_neg (abs_pos.mpr hx) ht (neg_neg_of_pos ha)]
        simp [r, one_div]
      _ = _ := by rw [Real.volume_Ioo, sub_neg_eq_add, ← two_mul]
  refine ⟨level, ?_, ?_⟩
  · intro t ht
    rw [level t ht, ENNReal.toReal_ofReal (by positivity),
      Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le,
      show -(1 / a) * a = -1 by field_simp, Real.rpow_neg_one]
    field_simp
  · intro h
    apply not_integrableOn_Ioi_rpow (-a * (1 / a))
    refine h.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : 0 < x := hx
    dsimp
    rw [abs_of_pos hx', Real.rpow_mul hx'.le]
