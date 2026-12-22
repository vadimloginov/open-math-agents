import OMAStatements.S_mo_262053
import Mathlib

-- ID: mo-262053
-- UTC: 2026-12-22T13:52:31Z
-- Source: 2758998b75192d9685240d1e0714ce275133deb7
-- Model: GPT-6


open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_262053.main := by
  intro n m hn
  have expand (f : ℕ → ℝ≥0∞) (r : ℕ) :
      (∑' t, f t) ^ r = ∑' k : Fin r → ℕ, ∏ j, f (k j) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ih, ← (Fin.consEquiv (n := r) (fun _ => ℕ)).tsum_eq, ENNReal.tsum_prod',
        ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro a
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro b
      simp [Fin.prod_univ_succ, Fin.consEquiv]
  let S : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Ioo 0 1)
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  let P (x : Fin n → ℝ) := ∏ i, x i
  have bounds (x : Fin n → ℝ) (hx : x ∈ S) : 0 < P x ∧ P x < 1 := by
    have hp : ∀ i ∈ Finset.univ, 0 < x i := fun i _ => (hx i trivial).1
    refine ⟨Finset.prod_pos hp, ?_⟩
    simpa [P] using Finset.prod_lt_prod_of_nonempty (g := fun _ => (1 : ℝ))
      hp (fun i _ => (hx i trivial).2) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let C (k : Fin m → ℕ) := ∏ j, (1 / ((k j : ℝ) + 1))
  let D (k : Fin m → ℕ) := ∑ j, k j
  have hc (k : Fin m → ℕ) : 0 ≤ C k := Finset.prod_nonneg fun _ _ => by positivity
  have hm (d : ℕ) : Measurable (fun x => ENNReal.ofReal (P x ^ d)) := by
    unfold P
    fun_prop
  unfold OMA.S_mo_262053.K
  calc
    _ = ∫⁻ x in S, ∑' k : Fin m → ℕ,
          ENNReal.ofReal (C k) * ENNReal.ofReal (P x ^ D k) := by
      apply setLIntegral_congr_fun hS
      intro x hx
      obtain ⟨hp, hlt⟩ := bounds x hx
      let z := P x
      have hz : 0 < z := hp
      let f (t : ℕ) := 1 / ((t : ℝ) + 1) * z ^ t
      have hf : HasSum f (-Real.log (1 - z) / z) := by
        have h := (Real.hasSum_pow_div_log_of_abs_lt_one
          (show |z| < 1 by rw [abs_of_pos hz]; exact hlt)).div_const z
        refine h.congr_fun ?_
        intro t
        dsimp [f]
        rw [pow_succ]
        field_simp
      have hnn (t : ℕ) : 0 ≤ f t := by unfold f; positivity
      change ENNReal.ofReal ((-Real.log (1 - z) / z) ^ m) = _
      rw [← hf.tsum_eq, ENNReal.ofReal_pow (tsum_nonneg hnn),
        ENNReal.ofReal_tsum_of_nonneg hnn hf.summable, expand]
      apply tsum_congr
      intro k
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => hnn (k j)), ← ENNReal.ofReal_mul (hc k)]
      simp only [f, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, C, D, z]
    _ = _ := by
      rw [lintegral_tsum (f := fun k x => ENNReal.ofReal (C k) * ENNReal.ofReal (P x ^ D k))
        (fun k => (measurable_const.mul (hm (D k))).aemeasurable)]
      apply tsum_congr
      intro k
      rw [lintegral_const_mul _ (hm (D k))]
      have hi : IntegrableOn (fun x => P x ^ D k) S := by
        have hcont : Continuous (fun x => P x ^ D k) := by unfold P; fun_prop
        apply (hcont.integrableOn_Icc (a := 0) (b := 1)).mono_set
        intro x hx
        exact ⟨fun i => (hx i trivial).1.le, fun i => (hx i trivial).2.le⟩
      have hnn : 0 ≤ᵐ[volume.restrict S] (fun x => P x ^ D k) := by
        filter_upwards [ae_restrict_mem hS] with x hx
        exact pow_nonneg (bounds x hx).1.le _
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ← ENNReal.ofReal_mul (hc k)]
      have moment (d : ℕ) : (∫ x in S, P x ^ d) = (1 / ((d : ℝ) + 1)) ^ n := by
        unfold S P
        simp_rw [← Finset.prod_pow]
        rw [volume_pi, Measure.restrict_pi_pi,
          integral_fintype_prod_eq_pow (fun t : ℝ => t ^ d), Fintype.card_fin,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          integral_pow]
        simp
      rw [moment, div_pow, one_pow, ← mul_div_assoc, mul_one]
      simp [D, C]
