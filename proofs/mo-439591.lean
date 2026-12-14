import OMAStatements.S_mo_439591
import Mathlib

-- Problem: mo-439591
-- Upstream: https://mathoverflow.net/questions/439591
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_439591.main := by
  intro n a b p t ha hb hp ht ht' he f
  have hs := sub_pos.mpr ht'
  have H : Real.HolderTriple (a / (1-t)) (b / t) p :=
    ⟨by simpa only [inv_div, one_div] using he.symm, by positivity, by positivity⟩
  have h := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i => |f i| ^ (1-t)) (g := fun i => |f i| ^ t) H
    (by intros; positivity) (by intros; positivity)
  simp_rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hs.le ht.le, sub_add_cancel,
    Real.rpow_one, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hs.ne',
    mul_div_cancel₀ _ ht.ne'] at h
  have k := Real.rpow_le_rpow (by positivity) h (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
    show p / (a / (1-t)) * (1/p) = 1/a * (1-t) by field_simp,
    show p / (b / t) * (1/p) = 1/b * t by field_simp] at k
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
  exact k
