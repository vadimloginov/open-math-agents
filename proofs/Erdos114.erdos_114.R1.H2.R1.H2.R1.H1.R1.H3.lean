import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos114.erdos_114.R1.H2.R1.H2.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.AuxStep
open Polynomial MeasureTheory Filter Set Finset Metric
open scoped ENNReal NNReal Topology BigOperators
noncomputable section

def energy (m : ℕ) (ξ : Fin m → ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖))

def deficit (m : ℕ) (G : ℂ[X]) (k : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)⁻¹ * (∫⁻ θ in Set.Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      (m:ℝ≥0∞) -
        (({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}.encard : ℝ≥0∞)))

lemma lintegral_dilate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [Measure.IsAddHaarMeasure μ] (r : ℝ) (hr : 0 < r) (f : V → ℝ≥0∞) :
    (∫⁻ z, f z ∂μ) = ENNReal.ofReal (r ^ Module.finrank ℝ V) *
      (∫⁻ z, f (r • z) ∂μ) := by
  have hp : 0 < r ^ Module.finrank ℝ V := pow_pos hr _
  have hm := (measurableEmbedding_const_smul₀ (α := V) hr.ne').lintegral_map (μ := μ) f
  rw [Measure.map_addHaar_smul μ hr.ne', abs_of_pos (inv_pos.mpr hp),
    lintegral_smul_measure, smul_eq_mul, ENNReal.ofReal_inv_of_pos hp] at hm
  rw [← hm, ENNReal.mul_inv_cancel_left (by simp [hp]) ENNReal.ofReal_ne_top]

lemma energy_scale {m : ℕ} (ξ : Fin m → ℂ) (r : ℝ) (hr : 0 < r) :
    energy m ξ = ENNReal.ofReal r * energy m (fun j => (r⁻¹ : ℝ) • ξ j) := by
  let η : Fin m → ℂ := fun j => (r⁻¹ : ℝ) • ξ j
  have hξ : ∀ j, r • η j = ξ j := by
    intro j
    change r • (r⁻¹ • ξ j) = ξ j
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hf : ∀ z : ℂ, ∀ j : Fin m,
      1 / (r • z - ξ j) = (r⁻¹ : ℝ) • (1 / (z - η j)) := by
    intro z j
    rw [← hξ j, ← smul_sub]
    simp only [Complex.real_smul, Complex.ofReal_inv, one_div, mul_inv_rev, mul_comm]
  unfold energy
  change _ = ENNReal.ofReal r * ((ENNReal.ofReal Real.pi)⁻¹ *
      (∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖1 / (z - η j)‖) -
        ‖∑ j, 1 / (z - η j)‖)))
  rw [lintegral_dilate (volume : Measure ℂ) r hr, Complex.finrank_real_complex]
  simp_rw [hf, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    ← Finset.mul_sum, ← Finset.smul_sum, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), ← mul_sub, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hr,
    ENNReal.ofReal_pow hr.le]
  have hne : ENNReal.ofReal r ≠ 0 := by simp [hr]
  rw [pow_two, mul_assoc (ENNReal.ofReal r), ENNReal.mul_inv_cancel_left hne ENNReal.ofReal_ne_top]
  ac_rfl

lemma energy_zero {m : ℕ} (ξ : Fin m → ℂ) (h : ∀ j, ξ j = 0) :
    energy m ξ = 0 := by
  unfold energy
  simp [h, Finset.sum_const, nsmul_eq_mul]

def normalized (m : ℕ) (G : ℂ[X]) (r : ℝ) : ℂ[X] :=
  C ((r:ℂ)^m)⁻¹ * G.comp (C (r:ℂ) * X)

lemma normalized_props {m : ℕ} {G : ℂ[X]} (hG : G.Monic) (hd : G.natDegree = m)
    (hc : G.coeff (m-1) = 0) {r : ℝ} (hr : 0 < r) :
    (normalized m G r).Monic ∧ (normalized m G r).natDegree = m ∧
      (normalized m G r).coeff (m-1) = 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hdeg : (normalized m G r).natDegree = m := by
    simp [normalized, natDegree_C_mul (inv_ne_zero (pow_ne_zero _ hr')),
      natDegree_comp, natDegree_C_mul_X _ hr', hd]
  refine ⟨?_, hdeg, ?_⟩
  · rw [Monic, ← coeff_natDegree, hdeg]
    simp [normalized, ← hd, hG.coeff_natDegree, pow_ne_zero _ hr']
  · simp [normalized, hc]

lemma normalized_roots {m : ℕ} {G : ℂ[X]} (ξ : Fin m → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = G.roots) {r : ℝ} (hr : 0 < r) :
    (List.ofFn (fun j => (r⁻¹ : ℝ) • ξ j) : Multiset ℂ) = (normalized m G r).roots := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := roots_comp_C_mul_X_add_C G (r : ℂ) 0 (isUnit_iff_ne_zero.mpr hr')
  simp only [map_zero, add_zero, sub_zero, Ring.inverse_eq_inv] at h
  rw [normalized, roots_C_mul _ (inv_ne_zero (pow_ne_zero _ hr')), h, ← hξ, Multiset.map_coe]
  simp only [List.map_ofFn, Function.comp_def, Complex.real_smul, Complex.ofReal_inv]

lemma eval_normalized (m : ℕ) (G : ℂ[X]) (r : ℝ) (z : ℂ) :
    (normalized m G r).eval z = ((r:ℂ)^m)⁻¹ * G.eval ((r:ℂ)*z) := by
  simp [normalized, eval_comp]

lemma deficit_scale (m k : ℕ) (G : ℂ[X]) (r : ℝ) (hr : 0 < r) (ψ : ℝ) :
    deficit m G k ψ = ENNReal.ofReal r * deficit m (normalized m G r) k ψ := by
  have hc : ∀ θ h : ℝ,
      ({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          (normalized m G r).eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0}).encard =
      ({x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+((r*h:ℝ):ℂ)*Complex.I))).im = 0}).encard := by
    intro θ h
    let S : Set ℝ := {x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          G.eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+((r*h:ℝ):ℂ)*Complex.I))).im = 0}
    have he : {x : ℝ | (Complex.exp (-(((ψ-(k:ℝ)*θ:ℝ):ℂ)*Complex.I)) *
          (normalized m G r).eval (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I))).im = 0} =
        (fun x : ℝ => r • x) ⁻¹' S := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, smul_eq_mul, eval_normalized]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_inv]
      have harg : (r:ℂ) * (Complex.exp ((θ:ℂ)*Complex.I)*((x:ℂ)+(h:ℂ)*Complex.I)) =
          Complex.exp ((θ:ℂ)*Complex.I)*((r*x:ℝ)+(r*h:ℝ)*Complex.I) := by
        push_cast
        ring
      rw [harg, ← mul_left_comm, Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_eq_zero.trans (or_iff_right (inv_ne_zero (pow_ne_zero _ hr.ne')))
    rw [he]
    exact Set.encard_preimage_of_bijective (MeasurableEquiv.smul₀ r hr.ne' : ℝ ≃ᵐ ℝ).bijective S
  unfold deficit
  conv_lhs =>
    congr
    · skip
    · arg 2
      intro θ
      rw [lintegral_dilate (volume : Measure ℝ) r hr, Module.finrank_self, pow_one]
  simp_rw [smul_eq_mul, ← hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ac_rfl
end
end OMA.AuxStep

open OMA.AuxStep in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1_H1_R1.H3
  dsimp only
  intro m k a b _ha _hb hunit G hG hd hc ξ hξ R hR hbound ψ
  subst m
  change ENNReal.ofReal a * energy G.natDegree ξ ≤
    deficit G.natDegree G k ψ + ENNReal.ofReal (R*b)
  rcases eq_or_lt_of_le hR with hzero | hpos
  · have hz : ∀ j, ξ j = 0 := by
      intro j
      apply norm_le_zero_iff.mp
      simpa [← hzero] using hbound j
    rw [energy_zero ξ hz, mul_zero]
    exact zero_le
  · let q := normalized G.natDegree G R
    let η : Fin G.natDegree → ℂ := fun j => (R⁻¹ : ℝ) • ξ j
    obtain ⟨hq, hdq, hcq⟩ := normalized_props hG rfl hc hpos
    have hη : (List.ofFn η : Multiset ℂ) = q.roots := normalized_roots ξ hξ hpos
    have hηbd : ∀ j, ‖η j‖ ≤ 1 := by
      intro j
      change ‖(R⁻¹ : ℝ) • ξ j‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact (mul_le_mul_of_nonneg_left (hbound j) (inv_nonneg.mpr hR)).trans
        (by rw [inv_mul_cancel₀ hpos.ne'])
    have hu : ENNReal.ofReal a * energy G.natDegree η ≤
        deficit G.natDegree q k ψ + ENNReal.ofReal b :=
      hunit q hq hdq hcq η hη hηbd ψ
    rw [energy_scale ξ R hpos, deficit_scale G.natDegree k G R hpos,
      ENNReal.ofReal_mul hR]
    change ENNReal.ofReal a * (ENNReal.ofReal R * energy G.natDegree η) ≤
      ENNReal.ofReal R * deficit G.natDegree q k ψ + ENNReal.ofReal R * ENNReal.ofReal b
    rw [mul_left_comm, ← mul_add]
    exact mul_le_mul_right hu _
