import OMAStatements.S_mo_267347
import Mathlib

-- Problem: mo-267347
-- Upstream: https://mathoverflow.net/questions/267347
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_267347

open OMA.S_mo_267347 Set MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal Pointwise
noncomputable section
variable {n : ℕ}

private theorem unit_norm (x : Sphere n) : ‖(x : Space n)‖ = 1 := by
  have h := x.property
  simpa only [Metric.mem_sphere, dist_zero_right] using h

private def rotMap (u v : Space n) (t : ℝ) : Space n →ₗ[ℝ] Space n where
  toFun w := w + ((Real.cos t - 1) * ⟪u,w⟫ - Real.sin t * ⟪v,w⟫) • u +
    (Real.sin t * ⟪u,w⟫ + (Real.cos t - 1) * ⟪v,w⟫) • v
  map_add' a b := by
    simp only [inner_add_right, mul_add, add_smul]
    module
  map_smul' c w := by
    simp only [RingHom.id_apply, real_inner_smul_right]
    module

private theorem rotMap_inner_left (u v w : Space n) (t : ℝ)
    (hu : ⟪u,u⟫ = 1) (_hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    ⟪u, rotMap u v t w⟫ = Real.cos t * ⟪u,w⟫ - Real.sin t * ⟪v,w⟫ := by
  change ⟪u, w + _ • u + _ • v⟫ = _
  simp only [inner_add_right, real_inner_smul_right, hu, huv, mul_one, mul_zero, add_zero]
  ring

private theorem rotMap_inner_right (u v w : Space n) (t : ℝ)
    (_hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    ⟪v, rotMap u v t w⟫ = Real.sin t * ⟪u,w⟫ + Real.cos t * ⟪v,w⟫ := by
  have hvu : ⟪v,u⟫ = 0 := by rwa [real_inner_comm]
  change ⟪v, w + _ • u + _ • v⟫ = _
  simp only [inner_add_right, real_inner_smul_right, hv, hvu, mul_one, mul_zero, add_zero]
  ring

private def rotIso (u v : Space n) (t : ℝ)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    Space n ≃ₗᵢ[ℝ] Space n := by
  have hvu : ⟪v,u⟫ = 0 := by rwa [real_inner_comm]
  let L : Space n →ₗᵢ[ℝ] Space n :=
    { rotMap u v t with
      norm_map' := fun w => by
        have h : ⟪rotMap u v t w, rotMap u v t w⟫ = ⟪w,w⟫ := by
          change ⟪w + _ • u + _ • v, w + _ • u + _ • v⟫ = _
          simp only [inner_add_left, inner_add_right, real_inner_smul_left,
            real_inner_smul_right, hu, hv, huv, hvu, real_inner_comm w u,
            real_inner_comm w v, mul_one, mul_zero, add_zero]
          linear_combination (⟪w,u⟫ ^ 2 + ⟪w,v⟫ ^ 2) * Real.sin_sq_add_cos_sq t
        simp only [real_inner_self_eq_norm_sq] at h
        nlinarith [norm_nonneg (rotMap u v t w), norm_nonneg w] }
  exact LinearIsometryEquiv.ofSurjective L (LinearMap.surjective_of_injective L.injective)

private theorem rotIso_apply (u v : Space n) (t : ℝ)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) (w : Space n) :
    rotIso u v t hu hv huv w = rotMap u v t w := rfl

private def projC (u v w : Space n) : ℂ := ⟨⟪u,w⟫, ⟪v,w⟫⟩

private theorem projC_measurable (u v : Space n) : Measurable (projC u v) := by
  apply Continuous.measurable
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.inner continuous_id).prodMk (continuous_const.inner continuous_id))

private theorem projC_rot (u v : Space n) (t : ℝ)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) (w : Space n) :
    projC u v (rotIso u v t hu hv huv w) =
      Complex.exp ((t : ℂ) * Complex.I) * projC u v w := by
  rw [rotIso_apply, Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp only [projC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_add, add_zero, rotMap_inner_left u v w t hu hv huv]
  · simp only [projC, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_add, add_zero, rotMap_inner_right u v w t hu hv huv]
    ring


private theorem hyperplane_null (u : Space n) (hu : u ≠ 0) :
    (volume : Measure (Space n)) {w | ⟪u,w⟫ = 0} = 0 := by
  let K := LinearMap.ker (innerₛₗ ℝ u)
  change volume (K : Set (Space n)) = 0
  apply Measure.addHaar_submodule volume K
  intro h
  have hm : u ∈ K := by rw [h]; trivial
  have he : ⟪u,u⟫ = 0 := hm
  exact hu (by simpa using he)

private abbrev BallMeasure (n : ℕ) : Measure (Space n) :=
  volume.restrict (ball 0 1)

private instance ballFinite : IsFiniteMeasure (BallMeasure n) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_ball_lt_top⟩

private abbrev Ang := AddCircle (2 * Real.pi)

private instance periodPositive : Fact (0 < (2 * Real.pi)) := ⟨Real.two_pi_pos⟩

private def angular (u v w : Space n) : Ang := (projC u v w).arg

private theorem angular_measurable (u v : Space n) : Measurable (angular u v) :=
  AddCircle.measurable_mk'.comp (Complex.measurable_arg.comp (projC_measurable u v))

private theorem ball_rot_preserving (u v : Space n) (t : ℝ)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    MeasurePreserving (rotIso u v t hu hv huv) (BallMeasure n) (BallMeasure n) := by
  let r := rotIso u v t hu hv huv
  have h := r.measurePreserving.restrict_preimage (@measurableSet_ball (Space n) _ _ _ 0 1)
  have he : r ⁻¹' ball 0 1 = ball 0 1 := by
    ext w
    simp [Metric.mem_ball, dist_zero_right]
  rw [he] at h
  exact h

private theorem angular_rot (u v : Space n) (t : ℝ)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    (fun w => angular u v (rotIso u v t hu hv huv w)) =ᵐ[BallMeasure n]
      (fun w => (t : Ang) + angular u v w) := by
  have hzero : ∀ᵐ w ∂(volume : Measure (Space n)), ⟪u,w⟫ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hyperplane_null u (by intro h; simp [h] at hu)
  filter_upwards [ae_restrict_of_ae (s := ball 0 1) hzero] with w hw
  have hz : projC u v w ≠ 0 := by
    intro h
    exact hw (congrArg Complex.re h)
  change ((Complex.arg (projC u v (rotIso u v t hu hv huv w))) : Real.Angle) =
    (t : Real.Angle) + ((Complex.arg (projC u v w)) : Real.Angle)
  rw [projC_rot u v t hu hv huv, Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hz,
    Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod]

private theorem angular_law (u v : Space n)
    (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1) (huv : ⟪u,v⟫ = 0) :
    ∃ c : NNReal, (BallMeasure n).map (angular u v) = c • (volume : Measure Ang) := by
  let μ := (BallMeasure n).map (angular u v)
  let _ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let _ : μ.IsAddLeftInvariant := ⟨fun a => by
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : Ang) = a := QuotientAddGroup.mk_surjective a
    have h := angular_rot u v t hu hv huv
    have hp := ball_rot_preserving u v t hu hv huv
    change μ.map (fun x => (t : Ang) + x) = μ
    unfold μ
    have hm : Measurable (fun x : Ang => (t : Ang) + x) := by fun_prop
    rw [Measure.map_map hm (angular_measurable _ _)]
    change (BallMeasure n).map (fun w => (t : Ang) + angular u v w) = _
    rw [← Measure.map_congr h]
    change (BallMeasure n).map (angular u v ∘ rotIso u v t hu hv huv) = _
    rw [← Measure.map_map (angular_measurable _ _) hp.measurable, hp.map_eq]⟩
  exact ⟨_, Measure.isAddLeftInvariant_eq_smul_of_innerRegular μ volume⟩


private theorem ang_inj {a b : ℝ} (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hb : b ∈ Ioc (-Real.pi) Real.pi) (h : (a : Ang) = (b : Ang)) : a = b := by
  change (a : Real.Angle) = (b : Real.Angle) at h
  have h₁ := Real.Angle.toReal_coe_eq_self_iff.mpr ha
  have h₂ := Real.Angle.toReal_coe_eq_self_iff.mpr hb
  rw [← h₁, ← h₂, h]

private theorem angular_interval (u v : Space n) (c : NNReal)
    (hc : (BallMeasure n).map (angular u v) = c • (volume : Measure Ang))
    (a b : ℝ) (ha : -Real.pi < a) (hb : b ≤ Real.pi) :
    BallMeasure n {w | (projC u v w).arg ∈ Icc a b} = (c : ℝ≥0∞) * ENNReal.ofReal (b-a) := by
  let S := ((↑) : ℝ → Ang) '' Icc a b
  have hS : MeasurableSet S := (isCompact_Icc.image (AddCircle.continuous_mk' _)).isClosed.measurableSet
  have hint : ((↑) : ℝ → Ang) ⁻¹' S ∩ Ioc (-Real.pi) (-Real.pi + 2*Real.pi) = Icc a b := by
    ext r
    simp only [mem_inter_iff, mem_preimage, S, mem_image, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨s, ⟨hs₁, hs₂⟩, hsr⟩, hr₁, hr₂⟩
      have he : s = r := ang_inj ⟨ha.trans_le hs₁, hs₂.trans hb⟩
        ⟨hr₁, by linarith⟩ hsr
      rw [← he]
      exact ⟨hs₁, hs₂⟩
    · rintro ⟨hr₁, hr₂⟩
      exact ⟨⟨r, ⟨hr₁, hr₂⟩, rfl⟩, ha.trans_le hr₁, by linarith⟩
  have hvol : (volume : Measure Ang) S = ENNReal.ofReal (b-a) := by
    rw [← (AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)).measure_preimage hS.nullMeasurableSet,
      Measure.restrict_apply (AddCircle.measurable_mk' hS), hint, Real.volume_Icc]
  have hpre : angular u v ⁻¹' S = {w | (projC u v w).arg ∈ Icc a b} := by
    ext w
    change (∃ s ∈ Icc a b, (s : Ang) = ((projC u v w).arg : Ang)) ↔ _
    constructor
    · rintro ⟨s, hs, he⟩
      have heq := ang_inj ⟨ha.trans_le hs.1, hs.2.trans hb⟩ (Complex.arg_mem_Ioc _) he
      change (projC u v w).arg ∈ Icc a b
      rwa [← heq]
    · intro hw
      exact ⟨_, hw, rfl⟩
  rw [← hpre, ← Measure.map_apply (angular_measurable u v) hS, hc, Measure.smul_apply,
    hvol]
  rfl


private theorem sphere_to_ball (P : Space n → Prop) (hP : MeasurableSet {w | P w})
    (hom : ∀ r : ℝ, 0 < r → ∀ w, P (r • w) ↔ P w)
    (hn : Nontrivial (Space n)) :
    (volume : Measure (Space n)).toSphere {z | P (z : Space n)} =
      (Module.finrank ℝ (Space n)) * BallMeasure n {w | P w} := by
  have hsm : MeasurableSet {z : Sphere n | P (z : Space n)} := measurable_subtype_coe hP
  rw [Measure.toSphere_apply' _ hsm, Measure.restrict_apply hP]
  have hcone : Ioo (0 : ℝ) 1 • ((↑) '' {z : Sphere n | P (z : Space n)}) =
      ({w | P w} ∩ ball 0 1) \ {(0 : Space n)} := by
    have hsph : Ioo (0 : ℝ) 1 • sphere (0 : Space n) 1 = ball 0 1 \ {0} := by
      rw [Ioo_smul_sphere_zero (by norm_num) (by norm_num)]
      simp
    ext w
    constructor
    · rintro ⟨r, hr, z, ⟨a, ha, rfl⟩, rfl⟩
      have hmem : r • (a : Space n) ∈ Ioo (0:ℝ) 1 • sphere (0:Space n) 1 :=
        ⟨r, hr, a, a.property, rfl⟩
      rw [hsph] at hmem
      exact ⟨⟨(hom r hr.1 _).2 ha, hmem.1⟩, hmem.2⟩
    · rintro ⟨⟨hw, hb⟩, hz⟩
      have hmem : w ∈ Ioo (0:ℝ) 1 • sphere (0:Space n) 1 := by rw [hsph]; exact ⟨hb,hz⟩
      obtain ⟨r, hr, z, hzsp, rfl⟩ := hmem
      exact ⟨r, hr, z, ⟨⟨z,hzsp⟩, (hom r hr.1 _).1 hw, rfl⟩, rfl⟩
  rw [hcone, measure_sdiff_null (measure_singleton (0 : Space n))]

private theorem sphere_nontrivial (x : Sphere n) : Nontrivial (Space n) := by
  refine ⟨⟨x, 0, ?_⟩⟩
  intro h
  have hx := unit_norm x
  simp [h] at hx

private theorem sphere_hyperplane_null (x : Sphere n) :
    (volume : Measure (Space n)).toSphere {z : Sphere n | ⟪(x : Space n), (z : Space n)⟫ = 0} = 0 := by
  have hx := sphere_nontrivial x
  have hmeas : MeasurableSet {w : Space n | ⟪(x : Space n),w⟫ = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [sphere_to_ball _ hmeas (fun r hr w => by
      rw [real_inner_smul_right, mul_eq_zero, or_iff_right hr.ne']) hx]
  rw [Measure.restrict_apply hmeas, measure_mono_null inter_subset_left
      (hyperplane_null (x : Space n) (by
        intro h; have hx' := unit_norm x; simp [h] at hx')), mul_zero]


private theorem mul_nonpos_pos {a b : ℝ} (ha : 0 < a) : a * b ≤ 0 ↔ b ≤ 0 :=
  ⟨fun h => nonpos_of_mul_nonpos_right h ha, fun h => mul_nonpos_of_nonneg_of_nonpos ha.le h⟩

private theorem ball_angular_measures (x y : Sphere n) (α : ℝ)
    (hα : Real.pi / 2 < α) (hα' : α < 3 * Real.pi / 4)
    (hxy : ⟪(x : Space n), (y : Space n)⟫ = Real.cos α) :
    ∃ c : NNReal, c ≠ 0 ∧
      BallMeasure n {w | 0 ≤ ⟪(x : Space n),w⟫} =
        (c : ℝ≥0∞) * ENNReal.ofReal Real.pi ∧
      BallMeasure n {w | 0 ≤ ⟪(x : Space n),w⟫ ∧ ⟪(y : Space n),w⟫ ≤ 0} =
        (c : ℝ≥0∞) * ENNReal.ofReal α := by
  let u : Space n := x
  let v : Space n := (Real.sin α)⁻¹ • ((y : Space n) - Real.cos α • u)
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hu : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq]; simp [u, unit_norm x]
  have hy : ⟪(y : Space n), (y : Space n)⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp [unit_norm y]
  have huv : ⟪u,v⟫ = 0 := by
    simp only [v, real_inner_smul_right, inner_sub_right, hu, mul_one]
    change (Real.sin α)⁻¹ * (⟪(x : Space n), (y : Space n)⟫ - Real.cos α) = 0
    rw [hxy, sub_self, mul_zero]
  have hyu : ⟪(y : Space n),u⟫ = Real.cos α := by rw [real_inner_comm]; exact hxy
  have huy : ⟪u,(y : Space n)⟫ = Real.cos α := hxy
  have hv : ⟪v,v⟫ = 1 := by
    simp only [v, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, hu, hy, hyu, huy, mul_one]
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hy_eq : (y : Space n) = Real.cos α • u + Real.sin α • v := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]
    abel
  obtain ⟨c, hc⟩ := angular_law u v hu hv huv
  have hc0 : c ≠ 0 := by
    intro he
    have hp := congrArg (fun μ : Measure Ang => μ univ) hc
    rw [Measure.map_apply (angular_measurable u v) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, he, zero_smul] at hp
    simp only [Measure.coe_zero, Pi.zero_apply] at hp
    exact (measure_ball_pos (volume : Measure (Space n)) 0 one_pos).ne' hp
  refine ⟨c,hc0, ?_, ?_⟩
  · have he : {w : Space n | 0 ≤ ⟪u,w⟫} =
        {w : Space n | (projC u v w).arg ∈ Icc (-(Real.pi/2)) (Real.pi/2)} := by
      ext w
      change 0 ≤ (projC u v w).re ↔ _
      rw [← Complex.abs_arg_le_pi_div_two_iff, abs_le]
      rfl
    change BallMeasure n {w | 0 ≤ ⟪u,w⟫} = _
    rw [he, angular_interval u v c hc _ _ (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    ring_nf
  · have hzero : ∀ᵐ w ∂(volume : Measure (Space n)), ⟪u,w⟫ ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using hyperplane_null u (by intro h; simp [h] at hu)
    have he : {w : Space n | 0 ≤ ⟪u,w⟫ ∧ ⟪(y : Space n),w⟫ ≤ 0} =ᵐ[BallMeasure n]
        {w : Space n | (projC u v w).arg ∈ Icc (-(Real.pi/2)) (α-Real.pi/2)} := by
      filter_upwards [ae_restrict_of_ae (s := ball 0 1) hzero] with w hw
      let z := projC u v w
      have hz : z ≠ 0 := by intro hh; exact hw (congrArg Complex.re hh)
      have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hyw : ⟪(y : Space n),w⟫ = ‖z‖ * Real.cos (z.arg - α) := by
        calc
          _ = Real.cos α * z.re + Real.sin α * z.im := by
            rw [hy_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
            rfl
          _ = ‖z‖ * Real.cos (z.arg - α) := by
            rw [Real.cos_sub, ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
            ring
      apply propext
      change (0 ≤ z.re ∧ ⟪(y : Space n),w⟫ ≤ 0) ↔
        -(Real.pi/2) ≤ z.arg ∧ z.arg ≤ α-Real.pi/2
      rw [← Complex.abs_arg_le_pi_div_two_iff, abs_le, hyw, mul_nonpos_pos hnorm]
      constructor
      · rintro ⟨⟨hl,hr⟩, hcos⟩
        refine ⟨hl, ?_⟩
        by_contra h
        have hp := Real.cos_pos_of_mem_Ioo (x := z.arg - α) ⟨by linarith, by linarith⟩
        linarith
      · rintro ⟨hl,hr⟩
        refine ⟨⟨hl, by linarith [Real.pi_pos]⟩, ?_⟩
        rw [← Real.cos_neg]
        apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> linarith [Real.pi_pos]
    change BallMeasure n {w | 0 ≤ ⟪u,w⟫ ∧ ⟪(y : Space n),w⟫ ≤ 0} = _
    rw [measure_congr he, angular_interval u v c hc _ _ (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
    ring_nf


private def badHalf (y : Sphere n) : Set (Sphere n) :=
  {z | ⟪(y : Space n),(z : Space n)⟫ ≤ 0}

private theorem badHalf_measurable (y : Sphere n) : MeasurableSet (badHalf y) :=
  measurableSet_le (by fun_prop) measurable_const

private theorem cap_hemi (x : Sphere n) :
    cap x (Real.pi/2) = {z : Sphere n | 0 ≤ ⟪(x : Space n),(z : Space n)⟫} := by
  ext z
  simp only [cap, Real.cos_pi_div_two, mem_ofPred_eq, real_inner_comm (z : Space n) (x : Space n)]

private theorem hemisphere_law (x y : Sphere n) (α : ℝ)
    (hα : Real.pi / 2 < α) (hα' : α < 3 * Real.pi / 4)
    (hxy : ⟪(x : Space n), (y : Space n)⟫ = Real.cos α) :
    IsProbabilityMeasure (hemisLaw x) ∧ (hemisLaw x).real (badHalf y) = α / Real.pi := by
  obtain ⟨c, hc, hA, hB⟩ := ball_angular_measures x y α hα hα' hxy
  let _ := sphere_nontrivial x
  let μ := (volume : Measure (Space n)).toSphere
  let d := Module.finrank ℝ (Space n)
  have hd : 0 < d := Module.finrank_pos
  have hP : MeasurableSet {w : Space n | 0 ≤ ⟪(x : Space n),w⟫} :=
    measurableSet_le measurable_const (by fun_prop)
  have hQ' : MeasurableSet {w : Space n | ⟪(y : Space n),w⟫ ≤ 0} :=
    measurableSet_le (by fun_prop) measurable_const
  have hQ : MeasurableSet {w : Space n | 0 ≤ ⟪(x : Space n),w⟫ ∧ ⟪(y : Space n),w⟫ ≤ 0} :=
    hP.inter hQ'
  have hH : MeasurableSet (cap x (Real.pi/2)) := by
    rw [cap_hemi]
    exact measurable_subtype_coe hP
  have hHμ : μ (cap x (Real.pi/2)) = (d : ℝ≥0∞) * ((c : ℝ≥0∞) * ENNReal.ofReal Real.pi) := by
    rw [cap_hemi]
    change (volume : Measure (Space n)).toSphere _ = _
    rw [sphere_to_ball _ hP (fun r hr w => by
      rw [real_inner_smul_right, mul_nonneg_iff_of_pos_left hr]) (sphere_nontrivial x), hA]
  have hBμ : μ (cap x (Real.pi/2) ∩ badHalf y) =
      (d : ℝ≥0∞) * ((c : ℝ≥0∞) * ENNReal.ofReal α) := by
    rw [cap_hemi]
    change (volume : Measure (Space n)).toSphere
      {z | 0 ≤ ⟪(x : Space n),(z : Space n)⟫ ∧ ⟪(y : Space n),(z : Space n)⟫ ≤ 0} = _
    rw [sphere_to_ball _ hQ (fun r hr w => by
      rw [real_inner_smul_right, real_inner_smul_right, mul_nonneg_iff_of_pos_left hr,
        mul_nonpos_pos hr]) (sphere_nontrivial x), hB]
  have h0 : μ (cap x (Real.pi/2)) ≠ 0 := by
    rw [hHμ]
    exact mul_ne_zero (by exact_mod_cast hd.ne') (mul_ne_zero (by exact_mod_cast hc)
      (by simp [Real.pi_pos]))
  refine ⟨ProbabilityTheory.cond_isProbabilityMeasure h0, ?_⟩
  change (ProbabilityTheory.cond μ (cap x (Real.pi/2))).real (badHalf y) = _
  rw [measureReal_def, ProbabilityTheory.cond_apply hH, ENNReal.toReal_mul, ENNReal.toReal_inv,
    hHμ, hBμ]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_ofReal (show 0 ≤ α by linarith [Real.pi_pos])]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  field_simp

private theorem bad_boundary_null (x y : Sphere n) :
    hemisLaw x {z : Sphere n | ⟪(y : Space n),(z : Space n)⟫ = 0} = 0 := by
  unfold hemisLaw
  rw [ProbabilityTheory.cond_apply' (measurableSet_eq_fun (by fun_prop) measurable_const)]
  rw [measure_mono_null inter_subset_right (sphere_hyperplane_null y), mul_zero]


private theorem small_cap_of_pos (y a : Sphere n)
    (hpos : 0 < ⟪(y : Space n),(a : Space n)⟫) :
    ∃ β ∈ Ioo (0:ℝ) (Real.pi/4), cap y β ⊆ cap a (Real.pi/2) := by
  let U : Set (Sphere n) := {z | 0 < ⟪(a : Space n),(z : Space n)⟫}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hy : y ∈ U := by
    change 0 < ⟪(a : Space n),(y : Space n)⟫
    rwa [real_inner_comm]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  obtain ⟨δ, hδ, hcos⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_cos.continuousAt (x := 0)) (ε^2/2) (by positivity)
  let β := min (δ/2) (Real.pi/8)
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  have hβδ : β < δ := (min_le_left _ _).trans_lt (by linarith)
  have hβπ : β < Real.pi/4 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hc := hcos (show dist β 0 < δ by rwa [Real.dist_eq, sub_zero, abs_of_pos hβ])
  rw [Real.dist_eq, Real.cos_zero, abs_lt] at hc
  refine ⟨β, ⟨hβ,hβπ⟩, ?_⟩
  intro z hz
  change Real.cos β ≤ ⟪(z : Space n),(y : Space n)⟫ at hz
  have hdist : z ∈ ball y ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hn := norm_sub_sq_real (z : Space n) (y : Space n)
    rw [unit_norm z, unit_norm y] at hn
    nlinarith [norm_nonneg ((z : Space n) - (y : Space n)), hc.1]
  rw [cap_hemi]
  have hp : 0 < ⟪(a : Space n),(z : Space n)⟫ := hball hdist
  exact le_of_lt hp

private theorem covered_ae {m : ℕ} (x y : Sphere n) :
    covered (m := m) y =ᵐ[Measure.pi (fun _ : Fin m => hemisLaw x)]
      (univ.pi (fun _ : Fin m => badHalf y))ᶜ := by
  let _ : IsFiniteMeasure (hemisLaw x) := by unfold hemisLaw; infer_instance
  let _ : ∀ i : Fin m, SigmaFinite (hemisLaw x) := fun _ => inferInstance
  have hzero : ∀ᵐ a : Sphere n ∂hemisLaw x, ⟪(y : Space n),(a : Space n)⟫ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using bad_boundary_null x y
  have hall : ∀ᵐ a ∂Measure.pi (fun _ : Fin m => hemisLaw x),
      ∀ i : Fin m, ⟪(y : Space n),(a i : Space n)⟫ ≠ 0 := by
    apply ae_all_iff.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => hemisLaw x) (i := i)).eventually hzero
  filter_upwards [hall] with a ha
  apply propext
  change a ∈ covered y ↔ a ∉ univ.pi (fun _ : Fin m => badHalf y)
  simp only [mem_univ_pi, badHalf, mem_ofPred_eq, not_forall, not_le]
  constructor
  · rintro ⟨β, _, hsub⟩
    have hy : y ∈ cap y β := by
      change cos β ≤ ⟪(y : Space n),(y : Space n)⟫
      rw [real_inner_self_eq_norm_sq, unit_norm y, one_pow]
      exact cos_le_one _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hy)
    rw [cap_hemi] at hi
    have hh : 0 ≤ ⟪(y : Space n),(a i : Space n)⟫ := by
      rw [real_inner_comm]
      exact hi
    exact ⟨i, lt_of_le_of_ne hh (Ne.symm (ha i))⟩
  · rintro ⟨i, hi⟩
    obtain ⟨β, hβ, hsub⟩ := small_cap_of_pos y (a i) hi
    exact ⟨β,hβ,hsub.trans (subset_iUnion (fun j : Fin m => cap (a j) (Real.pi/2)) i)⟩

end
end OMA.Aux_mo_267347

open OMA.S_mo_267347 OMA.Aux_mo_267347 Set MeasureTheory Metric Real
open scoped RealInnerProductSpace ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_267347.main := by
  intro n m x y α hα hα' hxy
  obtain ⟨hp, hb⟩ := hemisphere_law x y α hα hα' hxy
  let _ : IsProbabilityMeasure (hemisLaw x) := hp
  let _ : ∀ i : Fin m, IsProbabilityMeasure (hemisLaw x) := fun _ => hp
  let _ : ∀ i : Fin m, SigmaFinite (hemisLaw x) := fun _ => inferInstance
  let ν : Measure (Fin m → Sphere n) := Measure.pi (fun _ : Fin m => hemisLaw x)
  let _ : IsProbabilityMeasure ν := by dsimp only [ν]; infer_instance
  change ν.real (covered y) = _
  let S : Set (Fin m → Sphere n) := univ.pi (fun _ : Fin m => badHalf y)
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun _ => badHalf_measurable y
  have he : covered (m := m) y =ᵐ[ν] (Sᶜ : Set (Fin m → Sphere n)) := covered_ae x y
  have huniv : ν.real univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hprod : ν.real S = (α / Real.pi)^m := by
    dsimp only [ν, S]
    rw [measureReal_def, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    rw [← measureReal_def, hb]
  calc
    ν.real (covered y) = ν.real (Sᶜ : Set (Fin m → Sphere n)) := measureReal_congr he
    _ = ν.real univ - ν.real S := measureReal_compl hs
    _ = _ := by rw [huniv, hprod]
