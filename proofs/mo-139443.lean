import OMAStatements.S_mo_139443
import Mathlib

-- Problem: mo-139443
-- Upstream: https://mathoverflow.net/questions/139443
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_139443

open MeasureTheory ENNReal Filter Set
open OMA.S_mo_139443
open scoped Topology

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {p : ℝ≥0∞} {u : E d → ℝ}

private theorem fdiff_eq_iterate (r : ℕ) (h : E d) (u : E d → ℝ) :
    fdiff r h u = (fwdDiff h)^[r] u := by
  ext x
  rw [fdiff, fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
  push_cast
  rw [smul_eq_mul, show r + k = r - k + 2 * k by omega, pow_add, pow_mul]
  norm_num

private theorem translate_memLp (hu : MemLp u p volume) (h : E d) :
    MemLp (fun x ↦ u (x + h)) p volume :=
  hu.comp_measurePreserving (measurePreserving_add_right volume h)

private theorem fwdDiff_memLp (hu : MemLp u p volume) (h : E d) :
    MemLp (fwdDiff h u) p volume :=
  (translate_memLp hu h).sub hu

private theorem iterate_memLp (hu : MemLp u p volume) (h : E d) (r : ℕ) :
    MemLp ((fwdDiff h)^[r] u) p volume := by
  induction r with
  | zero => exact hu
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact fwdDiff_memLp ih h

private def sumTranslate (h : E d) (v : E d → ℝ) : E d → ℝ :=
  (fun x ↦ v (x + h)) + v

private theorem sumTranslate_memLp (hu : MemLp u p volume) (h : E d) :
    MemLp (sumTranslate h u) p volume :=
  (translate_memLp hu h).add hu

private theorem sumTranslate_bound (hp : 1 ≤ p) (hu : MemLp u p volume) (h : E d) :
    eLpNorm (sumTranslate h u) p volume ≤ 2 * eLpNorm u p volume := by
  unfold sumTranslate
  refine (eLpNorm_add_le (translate_memLp hu h).1 hu.1 hp).trans_eq ?_
  rw [show (fun x ↦ u (x + h)) = u ∘ (fun x ↦ x + h) from rfl,
    eLpNorm_comp_measurePreserving hu.1 (measurePreserving_add_right volume h), two_mul]

private theorem iterate_sumTranslate_bound (hp : 1 ≤ p) (hu : MemLp u p volume)
    (h : E d) (r : ℕ) :
    eLpNorm ((sumTranslate h)^[r] u) p volume ≤ 2 ^ r * eLpNorm u p volume := by
  have hm (n : ℕ) : MemLp ((sumTranslate h)^[n] u) p volume := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact sumTranslate_memLp ih h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine (sumTranslate_bound hp (hm r) h).trans ?_
    gcongr

/-- The difference at a doubled step factors through the difference at the original step. -/
private theorem fdiff_double_bound (hp : 1 ≤ p) (hu : MemLp u p volume) (r : ℕ)
    (h : E d) :
    eLpNorm (fdiff r (h + h) u) p volume ≤ 2 ^ r * eLpNorm (fdiff r h u) p volume := by
  have he : fwdDiff (h + h) = sumTranslate h ∘ fwdDiff h := by
    funext v x
    simp only [Function.comp_apply, sumTranslate, Pi.add_apply, fwdDiff, add_assoc]
    ring
  have hc : Function.Commute (sumTranslate h) (fwdDiff h) := by
    intro v
    ext x
    simp only [sumTranslate, Pi.add_apply, fwdDiff, add_assoc]
    ring
  rw [fdiff_eq_iterate, fdiff_eq_iterate, he, hc.comp_iterate, Function.comp_apply]
  exact iterate_sumTranslate_bound hp (iterate_memLp hu h r) h r

private theorem modSm_mono (r : ℕ) : Monotone (modSm r u p) := by
  intro s t hst
  refine iSup_le fun h ↦ iSup_le fun hh ↦ ?_
  exact le_iSup_of_le h (le_iSup_of_le (Metric.closedBall_subset_closedBall hst hh) le_rfl)

private theorem modSm_double (hp : 1 ≤ p) (hu : MemLp u p volume) (r : ℕ)
    {t : ℝ} :
    modSm r u p (2 * t) ≤ 2 ^ r * modSm r u p t := by
  refine iSup_le fun h ↦ iSup_le fun hh ↦ ?_
  let k := (2 : ℝ)⁻¹ • h
  have hk : k ∈ Metric.closedBall (0 : E d) t := by
    rw [Metric.mem_closedBall, dist_zero_right, show ‖k‖ = 2⁻¹ * ‖h‖ by
      simp [k, norm_smul]]
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    linarith
  have he : k + k = h := by
    rw [← two_smul ℝ k, show k = (2 : ℝ)⁻¹ • h from rfl, smul_smul]
    norm_num
  rw [← he]
  refine (fdiff_double_bound hp hu r k).trans ?_
  gcongr
  exact le_iSup_of_le k (le_iSup_of_le hk le_rfl)

private theorem modSm_pow_two (hp : 1 ≤ p) (hu : MemLp u p volume) (r n : ℕ)
    {t : ℝ} :
    modSm r u p ((2 : ℝ) ^ n * t) ≤ (2 ^ n) ^ r * modSm r u p t := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_pow, mul_assoc]
    refine (modSm_double hp hu r).trans ?_
    gcongr

private theorem inverse_lintegral_top {R : ℝ} (hR : 0 < R) :
    ∫⁻ t in Ioo 0 R, ENNReal.ofReal t⁻¹ = ⊤ := by
  by_contra h
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 R)] (fun x : ℝ ↦ x⁻¹) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ inv_nonneg.mpr hx.1.le
  have hi : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 R) :=
    ⟨measurable_inv.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr h)⟩
  have hi' : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 R) := by
    simpa only [Real.rpow_neg_one] using hi
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).mp hi')

/-- Choose a dyadic multiple of the smaller radius between the larger radius and twice it. -/
private theorem scaled_modSm_lower (hp : 1 ≤ p) (hu : MemLp u p volume) (r : ℕ)
    {t R : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    modSm r u p R / ENNReal.ofReal ((2 * R) ^ r) ≤
      ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u p t := by
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near
    (show (1 : ℝ) ≤ R / t by rw [le_div_iff₀ ht, one_mul]; exact htR)
    (show (1 : ℝ) < 2 by norm_num)
  have hlo' := (le_div_iff₀ ht).mp hlo
  have hhi' := (div_lt_iff₀ ht).mp hhi
  have hRt : 0 < R := ht.trans_le htR
  have hK : 0 < (2 * R) ^ r := by positivity
  apply (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hK).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  calc
    modSm r u p R ≤ modSm r u p ((2 : ℝ) ^ (n + 1) * t) := modSm_mono r hhi'.le
    _ ≤ (2 ^ (n + 1)) ^ r * modSm r u p t := modSm_pow_two hp hu r _
    _ ≤ ENNReal.ofReal ((2 * R / t) ^ r) * modSm r u p t := by
      have hscale : (2 : ℝ) ^ (n + 1) ≤ 2 * R / t := by
        rw [le_div_iff₀ ht, pow_succ', mul_assoc]
        linarith
      have he : ENNReal.ofReal (((2 : ℝ) ^ (n + 1)) ^ r) = (2 ^ (n + 1)) ^ r := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
        norm_num
      rw [← he]
      gcongr
    _ = (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u p t) *
        ENNReal.ofReal ((2 * R) ^ r) := by
      rw [Real.rpow_neg ht.le, Real.rpow_natCast, div_pow, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity)]
      ac_rfl

private theorem modSm_eq_zero (hp : 1 ≤ p) (hu : MemLp u p volume) (r : ℕ)
    {q : ℝ} (hq : 0 < q)
    (hfin : ∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u p t) ^ q *
        ENNReal.ofReal t⁻¹ ≠ ⊤) {R : ℝ} (hR : 0 < R) :
    modSm r u p R = 0 := by
  by_contra hm
  let c := min (modSm r u p R / ENNReal.ofReal ((2 * R) ^ r)) 1
  have hc : c ≠ 0 := by
    have hpos : 0 < modSm r u p R / ENNReal.ofReal ((2 * R) ^ r) := by
      rw [ENNReal.div_eq_inv_mul]
      exact ENNReal.mul_pos (by simp) hm
    exact (lt_min hpos zero_lt_one).ne'
  have hcq : c ^ q ≠ 0 := by
    exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hc) hq.le).ne'
  have hcqtop : c ^ q ≠ ⊤ :=
    ((ENNReal.rpow_le_rpow (min_le_right _ _) hq.le).trans_lt (by simp)).ne
  apply hfin (top_le_iff.mp ?_)
  calc
    ⊤ = ∫⁻ t in Ioo 0 R, c ^ q * ENNReal.ofReal t⁻¹ := by
      rw [lintegral_const_mul' _ _ hcqtop, inverse_lintegral_top hR, ENNReal.mul_top hcq]
    _ ≤ ∫⁻ t in Ioo 0 R, (ENNReal.ofReal (t ^ (-(r : ℝ))) * modSm r u p t) ^ q *
        ENNReal.ofReal t⁻¹ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      gcongr
      exact (min_le_left _ _).trans (scaled_modSm_lower hp hu r ht.1 ht.2.le)
    _ ≤ _ := lintegral_mono_set Ioo_subset_Ioi_self

private theorem eq_zero_of_all_first_diffs (hd : 0 < d) (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (hu : MemLp u p volume) (hzero : ∀ h : E d, fwdDiff h u =ᵐ[volume] 0) :
    u =ᵐ[volume] 0 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let v : E d → ℝ := hu.1.mk u
  have huv : u =ᵐ[volume] v := hu.1.ae_eq_mk
  have hv : Measurable v := hu.1.measurable_mk
  have htrans (h : E d) : ∀ᵐ x ∂volume, v (x + h) = v x := by
    have hh := huv.comp_tendsto
      (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae
    filter_upwards [hh, huv, hzero h] with x hx hx' hz
    change u (x + h) = v (x + h) at hx
    change u (x + h) - u x = 0 at hz
    exact hx.symm.trans ((sub_eq_zero.mp hz).trans hx')
  have hmeas : MeasurableSet {z : E d × E d | v (z.2 + z.1) = v z.2} :=
    measurableSet_eq_fun (hv.comp (measurable_snd.add measurable_fst)) (hv.comp measurable_snd)
  obtain ⟨x, hx⟩ := ((Measure.ae_ae_comm (μ := volume) (ν := volume) hmeas).mp
    (Eventually.of_forall htrans)).exists
  have hvconst : v =ᵐ[volume] fun _ ↦ v x := by
    have hh := (measurePreserving_add_right volume (-x)).quasiMeasurePreserving.tendsto_ae.eventually hx
    filter_upwards [hh] with y hy
    change v (x + (y + -x)) = v x at hy
    rw [show x + (y + -x) = y by abel] at hy
    exact hy
  have huconst := huv.trans hvconst
  have hmem := MemLp.ae_eq huconst hu
  have hval : v x = 0 := by
    by_contra hn
    have ht : eLpNorm (fun _ : E d ↦ v x) p volume = ⊤ := by
      rw [eLpNorm_const' _ hp0 hpt, measure_univ_of_isAddLeftInvariant,
        ENNReal.top_rpow_of_pos (one_div_pos.mpr (ENNReal.toReal_pos hp0 hpt)), ENNReal.mul_top]
      simpa using hn
    exact hmem.eLpNorm_ne_top ht
  change u =ᵐ[volume] (fun _ : E d ↦ (0 : ℝ))
  simpa only [hval] using huconst

/-- A translation-invariant first difference grows linearly under multiples of the step. -/
private theorem first_diff_eq_zero_of_second (hp : 1 ≤ p) (hp0 : p ≠ 0)
    (hu : MemLp u p volume) (h : E d)
    (hzero : fwdDiff h (fwdDiff h u) =ᵐ[volume] 0) : fwdDiff h u =ᵐ[volume] 0 := by
  let v := fwdDiff h u
  have hinv : ∀ᵐ x ∂volume, v (x + h) = v x := hzero.mono fun _ hx ↦ sub_eq_zero.mp hx
  have htel (n : ℕ) : fwdDiff (n • h) u =ᵐ[volume] n • v := by
    induction n with
    | zero => exact Eventually.of_forall fun x ↦ by simp [fwdDiff]
    | succ n ih =>
      have hh := ih.comp_tendsto
        (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae
      filter_upwards [hh, hinv] with x hx hx'
      change u (x + h + n • h) - u (x + h) = n • v (x + h) at hx
      rw [hx', nsmul_eq_mul] at hx
      change u (x + (n + 1) • h) - u x = (n + 1) • v x
      rw [succ_nsmul', ← add_assoc, succ_nsmul, nsmul_eq_mul]
      have hvx : v x = u (x + h) - u x := rfl
      linarith
  have hbound (n : ℕ) : (n : ℝ≥0∞) * eLpNorm v p volume ≤ 2 * eLpNorm u p volume := by
    rw [← eLpNorm_nsmul, ← eLpNorm_congr_ae (htel n)]
    refine (eLpNorm_sub_le (translate_memLp hu (n • h)).1 hu.1 hp).trans_eq ?_
    rw [show (fun x ↦ u (x + n • h)) = u ∘ (fun x ↦ x + n • h) from rfl,
      eLpNorm_comp_measurePreserving hu.1 (measurePreserving_add_right volume (n • h)), two_mul]
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) * eLpNorm v p volume)
      atTop (𝓝 (⊤ * eLpNorm v p volume)) :=
    ENNReal.Tendsto.mul_const ENNReal.tendsto_nat_nhds_top (Or.inl ENNReal.top_ne_zero)
  have hle := le_of_tendsto hlim (Eventually.of_forall hbound)
  apply (eLpNorm_eq_zero_iff (fwdDiff_memLp hu h).1 hp0).mp
  by_contra hn
  change eLpNorm v p volume ≠ 0 at hn
  rw [ENNReal.top_mul hn] at hle
  exact ((ENNReal.mul_lt_top (by simp) hu.eLpNorm_lt_top).not_ge hle)

private theorem eq_zero_of_all_iterated_diffs (hd : 0 < d) (hp : 1 ≤ p) (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) (hu : MemLp u p volume) (r : ℕ)
    (hzero : ∀ h : E d, (fwdDiff h)^[r] u =ᵐ[volume] 0) :
    u =ᵐ[volume] 0 := by
  have descend (h : E d) (n : ℕ) (v : E d → ℝ) (hv : MemLp v p volume)
      (hz : (fwdDiff h)^[n + 1] v =ᵐ[volume] 0) : fwdDiff h v =ᵐ[volume] 0 := by
    induction n generalizing v with
    | zero => simpa only [Nat.zero_add, Function.iterate_one] using hz
    | succ n ih =>
      apply first_diff_eq_zero_of_second hp hp0 hv h
      rw [Function.iterate_succ_apply] at hz
      exact ih (fwdDiff h v) (fwdDiff_memLp hv h) hz
  cases r with
  | zero => exact hzero 0
  | succ r =>
    apply eq_zero_of_all_first_diffs hd hp0 hpt hu
    exact fun h ↦ descend h r u hu (hzero h)

end OMA.Aux_mo_139443

theorem OMA.solution : type_of% @OMA.S_mo_139443.main := by
  open MeasureTheory ENNReal OMA.S_mo_139443 OMA.Aux_mo_139443 in
  intro d hd r _ p q hp hq u hu hfin
  have hp' : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (zero_lt_one.trans_le hp').ne'
  apply eq_zero_of_all_iterated_diffs hd hp' hp0 ENNReal.ofReal_ne_top hu r
  intro h
  have hR : 0 < ‖h‖ + 1 := by positivity
  have hh : h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖h‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hnorm : eLpNorm (fdiff r h u) (ENNReal.ofReal p) volume = 0 := by
    apply le_antisymm _ bot_le
    have hle : eLpNorm (fdiff r h u) (ENNReal.ofReal p) volume ≤
        modSm r u (ENNReal.ofReal p) (‖h‖ + 1) :=
      le_iSup_of_le h (le_iSup_of_le hh le_rfl)
    exact hle.trans_eq (modSm_eq_zero hp' hu r (zero_lt_one.trans_le hq) hfin hR)
  rw [fdiff_eq_iterate] at hnorm
  exact (eLpNorm_eq_zero_iff (iterate_memLp hu h r).1 hp0).mp hnorm
