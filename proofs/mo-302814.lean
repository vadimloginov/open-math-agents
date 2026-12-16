import OMAStatements.S_mo_302814
import Mathlib

-- Problem: mo-302814
-- Upstream: https://mathoverflow.net/questions/302814
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set MeasureTheory Real OMA.S_mo_302814

namespace OMA.Aux_mo_302814

noncomputable def e : Space 1 ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
def D := e ⁻¹' Ioo 0 π

lemma op : IsOpen D := isOpen_Ioo.preimage e.continuous

lemma cp : IsCompact (closure D) := by
  rw [D, ← e.preimage_closure, closure_Ioo pi_pos.ne]
  exact e.isCompact_preimage.mpr isCompact_Icc

lemma middle : MiddleEstimate D D 1 := by
  refine ⟨1, one_pos, fun u hu => ?_⟩
  rw [one_mul]
  apply setIntegral_mono_set
  · exact ((hu.1.pow 2).integrableOn_compact (cp.prod isCompact_Icc)).mono_set
      (prod_mono subset_closure Ioo_subset_Icc_self)
  · exact Filter.Eventually.of_forall fun z => sq_nonneg _
  · apply Filter.Eventually.of_forall
    intro z hz
    exact ⟨hz.1, lt_trans (by norm_num) hz.2.1, lt_trans hz.2.2 (by norm_num)⟩

noncomputable def wave (n : ℕ) (x : Space 1) (t : ℝ) :=
  sin (n * x 0) * exp ((n : ℝ)^2 * t)

lemma sol (n : ℕ) : IsSolution D 1 (wave n) := by
  refine ⟨by unfold wave; fun_prop, ?_, ?_⟩
  · intro x hx t _
    rw [D, ← e.preimage_frontier, frontier_Ioo pi_pos] at hx
    change x 0 = 0 ∨ x 0 = π at hx
    rcases hx with h | h <;> simp [wave, h, sin_nat_mul_pi]
  intro x _ t _
  have ht := (((hasDerivAt_id' t).const_mul ((n : ℝ)^2)).exp).const_mul (sin (n * x 0))
  refine ⟨ht.differentiableAt, ?_, ?_⟩
  · intro i
    fin_cases i
    simp [wave]
    all_goals fun_prop
  rw [Fin.sum_univ_one]
  simp only [wave, Function.update_self]
  have hd : deriv (fun y : ℝ => sin (n * y) * exp ((n : ℝ)^2 * t)) =
      fun y => cos (n * y) * (n * 1 : ℝ) * exp ((n : ℝ)^2 * t) := by
    funext y
    exact ((((hasDerivAt_id' y).const_mul (n : ℝ)).sin).mul_const _).deriv
  unfold wave
  rw [ht.deriv, hd, (((((hasDerivAt_id' (x 0)).const_mul (n : ℝ)).cos).mul_const
    (n * 1 : ℝ)).mul_const (exp ((n : ℝ)^2 * t))).deriv]
  ring

lemma mass (n : ℕ) (hn : 1 ≤ (n : ℝ)) :
    0 < ∫ x in D, sin (n * x 0) ^ 2 := by
  have hc : Continuous (fun x : Space 1 => sin (n * x 0) ^ 2) := by fun_prop
  apply (setIntegral_pos_iff_support_of_nonneg_ae (μ := volume) (s := D)
    (Filter.Eventually.of_forall fun x => sq_nonneg _)
    ((hc.continuousOn.integrableOn_compact cp).mono_set subset_closure)).mpr
  refine (hc.isOpen_support.inter op).measure_pos volume ?_
  have hn' : 0 < (n : ℝ) := by linarith
  refine ⟨fun _ => π / 2 / n, ?_, ?_⟩
  · change sin (n * (π / 2 / n)) ^ 2 ≠ 0
    rw [mul_div_cancel₀ _ hn'.ne', sin_pi_div_two]
    norm_num
  · change π / 2 / n ∈ Ioo (0 : ℝ) π
    exact ⟨by positivity, (div_lt_iff₀ hn').mpr (by nlinarith [pi_pos])⟩

lemma sqwave (n : ℕ) (x : Space 1) (t : ℝ) :
    wave n x t ^ 2 = sin (n * x 0) ^ 2 * exp (2 * (n : ℝ)^2 * t) := by
  rw [wave, mul_pow, sq (exp _), ← exp_add]
  ring_nf

end OMA.Aux_mo_302814

open OMA.Aux_mo_302814

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302814.main) := by
  intro h
  have hc : IsConnected D := e.isConnected_preimage.mpr (isConnected_Ioo pi_pos)
  obtain ⟨C, hC, bound⟩ :=
    (h 1 one_pos D D 1 op hc cp op hc.nonempty (Subset.refl _) one_pos).2.mpr middle
  obtain ⟨n, hn⟩ := exists_nat_gt (C + 1)
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  let k := 2 * (n : ℝ)^2
  have hk : C < k := by unfold k; nlinarith
  have hk0 := hC.trans hk
  have b := bound (wave n) (sol n)
  unfold sliceEnergy observation at b
  simp only [sqwave, mul_one] at b
  rw [integral_mul_const, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (fun x : Space 1 => sin (n * x 0) ^ 2) (fun t => exp (k * t))] at b
  have ht : (∫ t in Ioo (0 : ℝ) 1, exp (k * t)) = (exp k - 1) / k := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left exp hk0.ne', integral_exp, mul_one, mul_zero,
      exp_zero, smul_eq_mul, div_eq_inv_mul]
  rw [ht, mul_left_comm C] at b
  have bad := le_of_mul_le_mul_left b (mass n hn1)
  rw [← mul_div_assoc, le_div_iff₀ hk0] at bad
  nlinarith [mul_lt_mul_of_pos_left hk (exp_pos k)]
