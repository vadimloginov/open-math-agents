import OMAStatements.S_mo_373166
import Mathlib

-- Problem: mo-373166
-- Upstream: https://mathoverflow.net/questions/373166
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_373166

open OMA.S_mo_373166 MeasureTheory

lemma weak_map {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : V →L[ℝ] W) (T : ℝ) (u v : ℝ → V)
    (hu : IntervalIntegrable u volume 0 T) (hv : IntervalIntegrable v volume 0 T)
    (h : isWeakTimeDeriv T u v) :
    isWeakTimeDeriv T (fun t => L (u t)) (fun t => L (v t)) := by
  intro φ φ' hφ hφ' h0 hT
  have hc : ContinuousOn φ (Set.uIcc 0 T) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hu' := hu.continuousOn_smul hφ'
  have hv' := hv.continuousOn_smul hc
  simpa only [map_smul, map_neg, ← L.intervalIntegral_comp_comm hu',
    ← L.intervalIntegral_comp_comm hv'] using congrArg L (h φ φ' hφ hφ' h0 hT)

lemma weak_of_deriv {u v : ℝ → ℝ} (h : ∀ t, HasDerivAt u (v t) t)
    (hv : Continuous v) (T : ℝ) : isWeakTimeDeriv T u v := by
  intro φ φ' hφ hφ' h0 hT
  have hc : ContinuousOn φ (Set.uIcc 0 T) :=
    fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hu : Continuous u := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu.continuousOn hc (fun t _ => h t) (fun t ht => hφ t (Set.mem_Icc_of_Ioo ht))
    (hv.intervalIntegrable 0 T) hφ'.intervalIntegrable
  simpa [smul_eq_mul, h0, hT, mul_comm] using hi

lemma posbase (k : ℕ) : 0 < (k : ℝ) + 1 := by positivity
lemma base_ne (k : ℕ) : (k : ℝ) + 1 ≠ 0 := (posbase k).ne'
lemma base_ge (k : ℕ) : 1 ≤ ((k : ℝ) + 1)^2 := by
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

lemma ssq : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)^2) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

lemma unorm (t : ℝ) (k : ℕ) :
    (counterU t k).1^2 + (counterU t k).2^2 = (1 : ℝ) / ((k : ℝ)+1)^4 := by
  simp only [counterU, div_pow]
  rw [← add_div, Real.cos_sq_add_sin_sq]
  congr 1
  ring

lemma vnorm (t : ℝ) (k : ℕ) :
    (counterV t k).1^2 + (counterV t k).2^2 = 1 := by
  simp only [counterV, neg_sq]
  exact Real.sin_sq_add_cos_sq _

lemma part_u (t : ℝ) :
    inH1 (counterU t) ∧
    (∑' k : ℕ, ((k : ℝ)+1)^2 * ((counterU t k).1^2 + (counterU t k).2^2)) =
    ∑' k : ℕ, (1 : ℝ)/((k : ℝ)+1)^2 := by
  have h : (fun k : ℕ => ((k : ℝ)+1)^2 * ((counterU t k).1^2 + (counterU t k).2^2)) =
      (fun k : ℕ => (1 : ℝ)/((k : ℝ)+1)^2) := by
    funext k
    rw [unorm]
    field_simp [base_ne k]
  unfold inH1
  rw [h]
  exact ⟨ssq, rfl⟩

lemma part_v (t : ℝ) :
    inHNeg1 (counterV t) ∧
    (∑' k : ℕ, ((counterV t k).1^2 + (counterV t k).2^2)/((k : ℝ)+1)^2) =
    ∑' k : ℕ, (1 : ℝ)/((k : ℝ)+1)^2 := by
  unfold inHNeg1
  simp only [vnorm, and_true]
  exact ssq

lemma part_not (t : ℝ) : ¬ inH1 (counterV t) := by
  unfold inH1
  simp only [vnorm, mul_one]
  intro h
  have hs : Summable (fun _ : ℕ => (1 : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ => zero_le_one) base_ge h
  exact one_ne_zero ((summable_const_iff (β := ℕ) (1 : ℝ)).mp hs)

lemma deriv_fst (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (counterU t k).1) (counterV t k).1 t := by
  unfold counterU counterV
  dsimp
  have h := (((hasDerivAt_id' t).const_mul (((k : ℝ)+1)^2)).cos).div_const (((k : ℝ)+1)^2)
  simpa only [mul_one, mul_div_cancel_right₀ _ (pow_ne_zero 2 (base_ne k))] using h

lemma deriv_snd (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (counterU t k).2) (counterV t k).2 t := by
  unfold counterU counterV
  dsimp
  have h := (((hasDerivAt_id' t).const_mul (((k : ℝ)+1)^2)).sin).div_const (((k : ℝ)+1)^2)
  simpa only [mul_one, mul_div_cancel_right₀ _ (pow_ne_zero 2 (base_ne k))] using h

lemma vc_fst (k : ℕ) : Continuous (fun t => (counterV t k).1) := by
  unfold counterV
  fun_prop

lemma vc_snd (k : ℕ) : Continuous (fun t => (counterV t k).2) := by
  unfold counterV
  fun_prop

lemma abs_bound (d x : ℝ) (hd : 0 < d) :
    2 * |x| ≤ d * x^2 + 1/d := by
  apply (mul_le_mul_iff_of_pos_right hd).mp
  rw [← sq_abs x]
  calc
    2 * |x| * d ≤ d * (d * |x|^2) + 1 := by
      nlinarith [sq_nonneg (d * |x| - 1)]
    _ = (d * |x|^2 + 1/d) * d := by field_simp

lemma wsum (w : ℕ → ℝ × ℝ) (hw : inH1 w) :
    Summable (fun k => |(w k).1| + |(w k).2|) := by
  unfold inH1 at hw
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hw.add ssq)
  intro k
  have hd : 0 < ((k : ℝ) + 1)^2 := by positivity
  have h1 := abs_bound _ (w k).1 hd
  have h2 := abs_bound _ (w k).2 hd
  rw [mul_add]
  have h3 : 0 ≤ ((k : ℝ) + 1)^2 * (w k).1^2 := by positivity
  have h4 : 0 ≤ ((k : ℝ) + 1)^2 * (w k).2^2 := by positivity
  linarith only [h1, h2, h3, h4]

lemma vfst_bound (t : ℝ) (k : ℕ) : |(counterV t k).1| ≤ 1 := by
  simp only [counterV, abs_neg]
  exact Real.abs_sin_le_one _

lemma vsnd_bound (t : ℝ) (k : ℕ) : |(counterV t k).2| ≤ 1 := by
  simp only [counterV]
  exact Real.abs_cos_le_one _

lemma ufst_bound (t : ℝ) (k : ℕ) : |(counterU t k).1| ≤ 1 := by
  simp only [counterU, abs_div, abs_pow, abs_of_pos (posbase k)]
  exact (div_le_one (by positivity)).2 ((Real.abs_cos_le_one _).trans (base_ge k))

lemma usnd_bound (t : ℝ) (k : ℕ) : |(counterU t k).2| ≤ 1 := by
  simp only [counterU, abs_div, abs_pow, abs_of_pos (posbase k)]
  exact (div_le_one (by positivity)).2 ((Real.abs_sin_le_one _).trans (base_ge k))

lemma pair_bound (p q : ℝ × ℝ) (h1 : |p.1| ≤ 1) (h2 : |p.2| ≤ 1) :
    ‖p.1*q.1 + p.2*q.2‖ ≤ |q.1| + |q.2| := by
  rw [Real.norm_eq_abs]
  exact (abs_add_le _ _).trans (add_le_add (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h1) (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h2))

lemma pair_weak (T : ℝ) (w : ℕ → ℝ × ℝ) (hw : inH1 w) :
    isWeakTimeDeriv T (fun t => gelfandPair (counterU t) w)
      (fun t => gelfandPair (counterV t) w) := by
  let g (k : ℕ) (t : ℝ) := (counterU t k).1*(w k).1 + (counterU t k).2*(w k).2
  let g' (k : ℕ) (t : ℝ) := (counterV t k).1*(w k).1 + (counterV t k).2*(w k).2
  have hs := wsum w hw
  have hd (k : ℕ) (t : ℝ) : HasDerivAt (g k) (g' k t) t :=
    ((deriv_fst k t).mul_const _).add ((deriv_snd k t).mul_const _)
  have hb (k : ℕ) (t : ℝ) : ‖g' k t‖ ≤ |(w k).1| + |(w k).2| :=
    pair_bound _ _ (vfst_bound t k) (vsnd_bound t k)
  have h0 : Summable (fun k => g k 0) :=
    Summable.of_norm_bounded hs (fun k => pair_bound _ _ (ufst_bound 0 k) (usnd_bound 0 k))
  have hc (k : ℕ) : Continuous (g' k) :=
    ((vc_fst k).mul continuous_const).add ((vc_snd k).mul continuous_const)
  apply weak_of_deriv
  · exact hasDerivAt_tsum hs hd hb h0
  · exact continuous_tsum hc hs hb

lemma energy (t : ℝ) : gelfandPair (counterV t) (counterU t) = 0 := by
  unfold gelfandPair
  have h (k : ℕ) :
      (counterV t k).1 * (counterU t k).1 + (counterV t k).2 * (counterU t k).2 = 0 := by
    unfold counterV counterU
    dsimp
    ring
  simp only [h, tsum_zero]

end OMA.Aux_mo_373166

theorem OMA.solution : type_of% @OMA.S_mo_373166.main := by
  open OMA.Aux_mo_373166 OMA.S_mo_373166 in
  refine ⟨?_, ?_, ⟨part_u, part_v, ?_, pair_weak, part_not⟩, ?_⟩
  · exact @weak_map
  · intro W _ _ _ ℓ T u v hu hv h
    exact weak_map ℓ T u v hu hv h
  · intro T k
    exact ⟨weak_of_deriv (deriv_fst k) (vc_fst k) T,
      weak_of_deriv (deriv_snd k) (vc_snd k) T⟩
  · intro t
    exact ⟨by simp only [unorm], energy t⟩
