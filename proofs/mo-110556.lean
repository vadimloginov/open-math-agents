import OMAStatements.S_mo_110556
import Mathlib

-- Problem: mo-110556
-- Upstream: https://mathoverflow.net/questions/110556
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory OMA.S_mo_110556

namespace OMA.Aux_mo_110556

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma regularity {adj : G → ℝ} (ha : IsClassTest adj) {q : ℝ} (hq : |q| < 1) :
    (∀ x, Summable (fun n => logWeightTerm adj q n x)) ∧ IsClassTest (weight adj q) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn ha.1.continuousOn
  let u := fun n : ℕ => 2 * |q| ^ (n + 1) / (1 - |q|) * C
  have hu : Summable u := by
    simp only [u, pow_succ]
    exact (((summable_geometric_of_lt_one (abs_nonneg q) hq).mul_right |q|).mul_left
      2).div_const (1 - |q|) |>.mul_right C
  have hb (n : ℕ) (x : G) : ‖logWeightTerm adj q n x‖ ≤ u n := by
    have hd : 1 - |q| ≤ |1 - q ^ (n + 1)| := by
      apply le_trans _ (le_abs_self _)
      apply sub_le_sub_left
      refine (le_abs_self _).trans ?_
      rw [abs_pow]
      exact pow_le_of_le_one (abs_nonneg q) hq.le (by omega)
    rw [logWeightTerm, norm_mul]
    unfold u
    refine mul_le_mul ?_ (hC _ (Set.mem_univ _)) (norm_nonneg _) ?_
    · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_pow, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hd
    · have : 0 < 1 - |q| := by linarith
      positivity
  refine ⟨fun x => hu.of_norm_bounded (fun n => hb n x), ?_, ?_⟩
  · exact (continuous_tsum (f := logWeightTerm adj q)
      (fun n => continuous_const.mul (ha.1.comp (continuous_id.pow _))) hu hb).rexp
  · intro g x
    simp only [weight, logWeightTerm, conj_pow, ha.2]

end OMA.Aux_mo_110556

theorem OMA.solution : type_of% @OMA.S_mo_110556.main := by
  intro G ι _ _ _ _ _ _ _ m _ _ adj ha χ q hq hχ
  obtain ⟨hs, hw⟩ := OMA.Aux_mo_110556.regularity ha hq
  refine ⟨hs, ?_⟩
  intro w μ χp χm
  let r := fun x => Real.sqrt (w x)
  have hp (x : G) : 0 < w x := Real.exp_pos _
  have hr (f : G → ℂ) (hf : IsClassTest f) : IsClassTest (scale r f) := by
    refine ⟨(Complex.continuous_ofReal.comp hw.1.sqrt).mul hf.1, ?_⟩
    intro g x
    unfold scale r w
    rw [hw.2, hf.2]
  have cancel (i : ι) : scale r (χm i) = χ i := by
    funext x
    have hn : Real.sqrt (w x) ≠ 0 := (Real.sqrt_pos.2 (hp x)).ne'
    simp [scale, r, χm, hn]
  have move (f g : G → ℂ) : pair m (scale r f) g = pair m f (scale r g) := by
    unfold pair
    apply integral_congr_ae
    filter_upwards with x
    simp only [scale, Complex.star_def, map_mul, Complex.conj_ofReal]
    ring
  have square (g : G → ℂ) : scale r (scale r g) = scale w g := by
    funext x
    simp only [scale, r, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp x).le]
  have transfer (f g : G → ℂ) : pair μ f g = pair m (scale r f) (scale r g) := by
    rw [move, square]
    unfold pair μ
    rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (fun x => ENNReal.ofReal (w x)) from hw.1.measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards with x
    rw [ENNReal.toReal_ofReal (hp x).le, Complex.real_smul, scale]
    ring
  constructor
  · intro i j
    rw [transfer, cancel, cancel]
  intro f g hf hg
  have H := hχ _ _ (hr f hf) (hr g hg)
  constructor
  · rw [transfer]
    convert H using 1
    funext i
    unfold kernelTerm
    rw [transfer, transfer, cancel]
  · rw [move, square] at H
    convert H using 1
    funext i
    unfold kernelTerm
    change pair m f (scale r (χ i)) * pair m (scale r (χ i)) g = _
    rw [← move f, move (χ i)]
