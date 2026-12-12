import OMAStatements.S_mo_156757
import Mathlib

-- Problem: mo-156757
-- Upstream: https://mathoverflow.net/questions/156757
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_156757.main := by
  intro X E _ _ _ f hf r hr Z
  constructor
  · rintro ⟨g, hg, hz, b, hb, hbr, hdist⟩
    let c := (b + r) / 2
    have hbc : b < c := by unfold c; linarith
    have hc : 0 < c := hb.trans_lt hbc
    let t := fun x => min 1 (max 0 ((c - ‖f x‖) / (c - b)))
    have ht : Continuous t := by unfold t; fun_prop
    let h := fun x => f x + t x • (g x - f x)
    refine ⟨c, hc, by unfold c; linarith, h, hf.add (ht.smul (hg.sub hf)), ?_, ?_⟩
    · intro x
      rw [← hz x]
      by_cases hx : ‖f x‖ ≤ b
      · have ht1 : t x = 1 := min_eq_left (le_max_of_le_right
          ((one_le_div (sub_pos.mpr hbc)).2 (by linarith)))
        simp [h, ht1]
      · have hne (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
            f x + a • (g x - f x) ≠ 0 := by
          intro he
          have heq : a • (g x - f x) = -f x := by rw [← eq_neg_of_add_eq_zero_right he]
          have hn := congrArg norm heq
          rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at hn
          exact hx (hn ▸ (mul_le_of_le_one_left (norm_nonneg _) ha').trans (hdist x))
        have hgx := hne 1 zero_le_one le_rfl
        simp only [one_smul, add_sub_cancel] at hgx
        exact iff_of_false (hne (t x) (le_min zero_le_one (le_max_left _ _))
          (min_le_left _ _)) hgx
    · intro x hx
      have ht0 : t x = 0 := by
        unfold t
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx)
          (sub_nonneg.mpr hbc.le)), min_eq_right zero_le_one]
      simp [h, ht0]
  · rintro ⟨c, hc, hcr, h, hh, hz, hout⟩
    let d := (r - c) / 2
    have hd : 0 < d := by unfold d; linarith
    let t := fun x => (d + max 0 (‖f x‖ - c)) / (d + ‖h x‖)
    have ht : Continuous t := by
      unfold t
      exact (continuous_const.add (continuous_const.max (hf.norm.sub continuous_const))).div
        (continuous_const.add hh.norm) (fun x => (add_pos_of_pos_of_nonneg hd (norm_nonneg _)).ne')
    refine ⟨fun x => t x • h x, ht.smul hh, ?_, d + c, by positivity,
      by unfold d; linarith, ?_⟩
    · intro x
      have hp : 0 < t x := by unfold t; positivity
      simp [hp.ne', hz]
    · intro x
      change ‖t x • h x - f x‖ ≤ d + c
      have hp : 0 < d + ‖h x‖ := by positivity
      by_cases hx : c ≤ ‖f x‖
      · have he : t x - 1 = -(c / (d + ‖h x‖)) := by
          unfold t
          rw [max_eq_right (sub_nonneg.mpr hx), ← hout x hx]
          field_simp
          ring
        rw [← hout x hx, show t x • h x - h x = (t x - 1) • h x by rw [sub_smul, one_smul], he, norm_smul, Real.norm_eq_abs,
          abs_neg, abs_of_pos (div_pos hc hp), div_mul_eq_mul_div]
        apply le_trans _ (le_add_of_nonneg_left hd.le : c ≤ d + c)
        exact (div_le_iff₀ hp).2 (by nlinarith)
      · refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_not_ge hx))
        unfold t
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hx)), add_zero, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hd hp), div_mul_eq_mul_div]
        exact (div_le_iff₀ hp).2 (by nlinarith)
