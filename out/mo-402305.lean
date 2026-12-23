import OMAStatements.S_mo_402305
import Mathlib
-- ID: mo-402305
-- UTC: 2026-12-23T11:22:10Z
-- SHA: c39c9414f1686bb57a3c9efa3c28e3bc3e8aef6b
-- Model: GPT-6
open MeasureTheory Set Real OMA.S_mo_402305
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402305.main) := by
  intro claim
  let Ω := euclideanBall 1 1
  let u := fun (x : Fin 1 → ℝ) (t : ℝ) => log (1 + x 0 + (1-t) ^ (2/3:ℝ))
  let g := fun (_ : Fin 1) (x : Fin 1 → ℝ) (t : ℝ) => 1 / (1 + x 0 + (1-t) ^ (2/3:ℝ))
  let V := fun (_ : Fin 1) (_ : Fin 1 → ℝ) (t : ℝ) => (2/3:ℝ) * (1-t) ^ (-1/3:ℝ)
  let X := Fin 1 → ℝ
  let μ : Measure X := volume.restrict Ω
  let ν : Measure ℝ := volume.restrict (Ioo 0 1)
  let a := fun t : ℝ => (1-t) ^ (2/3:ℝ)
  let b := fun t : ℝ => (2/3:ℝ) * (1-t) ^ (-1/3:ℝ)
  have ha (t : ℝ) (ht : t < 1) : 0 < a t := Real.rpow_pos_of_pos (by linarith) _
  have hx (x : X) : x ∈ Ω ↔ -1 < x 0 ∧ x 0 < 1 := by
    change (∑ i : Fin 1, (x i)^2) < (1:ℝ)^2 ↔ _
    rw [Fin.sum_univ_one]
    constructor
    · intro h
      constructor <;> nlinarith
    · rintro ⟨l,r⟩
      nlinarith
  have hΩ : MeasurableSet Ω := by
    rw [show Ω = (fun x : X => x 0) ⁻¹' Ioo (-1) 1 from Set.ext hx]
    exact measurableSet_Ioo.preimage (measurable_pi_apply _)
  have mp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) μ
      (volume.restrict (Ioo (-1) 1)) := by
    unfold μ
    rw [show Ω = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Ioo (-1) 1 from Set.ext hx]
    exact (volume_preserving_funUnique _ _).restrict_preimage measurableSet_Ioo
  have : IsFiniteMeasure μ := by
    constructor
    rw [← Set.preimage_univ (f := MeasurableEquiv.funUnique (Fin 1) ℝ),
      mp.measure_preimage MeasurableSet.univ.nullMeasurableSet]
    exact measure_lt_top _ _
  have : IsFiniteMeasure ν := by unfold ν; infer_instance
  have prod : (volume.restrict (Ω ×ˢ Ioo (0:ℝ) 1)) = μ.prod ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have changeVar (F : X → ℝ) :
      (∫ x, F x ∂μ) = ∫ y in (-1:ℝ)..1, F (fun _ => y) := by
    rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    exact (mp.symm _).integral_comp' F |>.symm
  have weak (F D : ℝ → ℝ) (hD : ContinuousOn D (Icc (-1) 1))
      (hd : ∀ y ∈ Icc (-1:ℝ) 1, HasDerivAt F (D y) y) :
      IsWeakGrad Ω (fun x => F (x 0)) (fun _ x => D (x 0)) := by
    have lp (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (-1) 1)) :
        MemLp (fun x : X => f (x 0)) 2 μ := by
      obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
      apply MemLp.of_bound _ C
      · filter_upwards [ae_restrict_mem hΩ] with x h
        exact hC _ (Ioo_subset_Icc_self ((hx x).mp h))
      · exact (hf.comp (continuous_apply 0).continuousOn
          (fun x h => Ioo_subset_Icc_self ((hx x).mp h))).aestronglyMeasurable hΩ
    refine ⟨lp _ (fun y hy => (hd y hy).continuousAt.continuousWithinAt), fun _ => lp _ hD, ?_⟩
    intro ψ hψ _ hs i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    let L := fun y : ℝ => fun _ : Fin 1 => y
    have hl (y : ℝ) : HasDerivAt L (Pi.single 0 1) y := by
      apply hasDerivAt_pi.mpr
      intro j
      rw [Subsingleton.elim j 0, Pi.single_eq_same]
      exact hasDerivAt_id' _
    have hdψ (y : ℝ) : deriv (ψ ∘ L) y = fderiv ℝ ψ (L y) (Pi.single 0 1) :=
      (((hψ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt y (hl y)).deriv
    have hz (y : ℝ) (h : ¬ (-1 < y ∧ y < 1)) : (ψ ∘ L) y = 0 := by
      by_contra hn
      exact h ((hx _).mp (hs (subset_tsupport ψ hn)))
    have hc : ContDiff ℝ (⊤ : ℕ∞) (ψ ∘ L) := hψ.comp (by unfold L; fun_prop)
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (-1:ℝ)) (b := 1) (u := F) (u' := D) (v := ψ ∘ L) (v' := deriv (ψ ∘ L))
      (by rw [uIcc_of_le (by norm_num)]; exact hd)
      (fun y _ => (hc.differentiable (by simp) y).hasDerivAt)
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (by norm_num)]; exact hD))
      ((hc.continuous_deriv (by simp)).intervalIntegrable _ _)
    rw [hz 1 (by simp), hz (-1) (by simp), mul_zero, mul_zero, sub_zero, zero_sub] at H
    simp only [hdψ] at H
    rw [changeVar, changeVar]
    exact H
  have hs (t : ℝ) (ht : t < 1) : IsWeakGrad Ω (fun x => u x t) (fun i x => g i x t) := by
    have hp (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) : 0 < 1+y+a t := by linarith [hy.1, ha t ht]
    refine weak (fun y => log (1+y+a t)) (fun y => 1/(1+y+a t)) ?_ ?_
    · exact continuousOn_const.div (by fun_prop) (fun y hy => (hp y hy).ne')
    · intro y hy
      exact (((hasDerivAt_id' y).const_add 1).add_const (a t)).log (hp y hy).ne'
  have hi : Integrable (fun t => (a t)⁻¹) ν := by
    have H := (intervalIntegral.intervalIntegrable_rpow' (a := (1:ℝ)) (b := 0)
      (r := -(2/3:ℝ)) (by norm_num)).comp_sub_left 1
    simp only [sub_self, sub_zero] at H
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp H).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_neg (sub_nonneg.mpr ht.2.le) _
  have hb : MemLp b 2 ν := by
    apply (memLp_two_iff_integrable_sq (by unfold b; apply Measurable.aestronglyMeasurable; fun_prop)).mpr
    apply (hi.const_mul ((2/3:ℝ)^2)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [a,b]
    rw [mul_pow, ← Real.rpow_neg (sub_nonneg.mpr ht.2.le), ← Real.rpow_mul_natCast
      (sub_nonneg.mpr ht.2.le)]
    norm_num
  have intsq (t : ℝ) (ht : t < 1) :
      (∫ x, (g 0 x t)^2 ∂μ) = (a t)⁻¹ - (2+a t)⁻¹ := by
    rw [changeVar]
    have hp (y : ℝ) (hy : y ∈ uIcc (-1:ℝ) 1) : 0 < 1+y+a t := by
      rw [uIcc_of_le (by norm_num)] at hy
      linarith [hy.1, ha t ht]
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (-1:ℝ)) (b := 1) (f := fun y => -(1+y+a t)⁻¹)
      (f' := fun y => (1/(1+y+a t))^2)
      (by
        intro y hy
        convert ((((hasDerivAt_id' y).const_add 1).add_const (a t)).inv (hp y hy).ne').neg using 1
        · rfl
        · rw [div_pow, one_pow, neg_div, neg_neg])
      (by
        apply ContinuousOn.intervalIntegrable
        exact (continuousOn_const.div (by fun_prop) (fun y hy => (hp y hy).ne')).pow 2)
    change (∫ y in (-1:ℝ)..1, (1/(1+y+a t))^2) = _
    rw [H, show (1:ℝ)+1 = 2 by norm_num, add_neg_cancel, zero_add]
    ring
  have lg : MemLp (Function.uncurry (g 0)) 2 (μ.prod ν) := by
    have hm : StronglyMeasurable (fun z : X × ℝ => (g 0 z.1 z.2)^2) := by unfold g; fun_prop
    apply (memLp_two_iff_integrable_sq (by unfold Function.uncurry g; apply Measurable.aestronglyMeasurable; fun_prop)).mpr
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ((hs t ht.2).2.1 0).integrable_sq
    · apply hi.mono' hm.norm.integral_prod_left'.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_:ℝ)), intsq t ht.2]
      have h := ha t ht.2
      rw [abs_le]
      constructor
      · have hk := one_div_le_one_div_of_le h (show a t ≤ 2 + a t by linarith)
        rw [one_div, one_div] at hk
        linarith [inv_pos.mpr h]
      · exact sub_le_self _ (by positivity)
  have lu : MemLp (Function.uncurry u) 2 (μ.prod ν) := by
    refine ((memLp_const (3:ℝ)).add lg).mono (by unfold Function.uncurry u; apply Measurable.aestronglyMeasurable; fun_prop) ?_
    have rect : ∀ᵐ z ∂μ.prod ν, z ∈ Ω ×ˢ Ioo (0:ℝ) 1 := by
      rw [← prod]
      exact ae_restrict_mem (hΩ.prod measurableSet_Ioo)
    filter_upwards [rect] with z hz
    obtain ⟨l,r⟩ := (hx z.1).mp hz.1
    have hn : 0 < 1+z.1 0+a z.2 := by linarith [ha _ hz.2.2]
    have hu : a z.2 ≤ 1 := Real.rpow_le_one (by linarith [hz.2.2]) (by linarith [hz.2.1]) (by norm_num)
    change ‖log (1+z.1 0+a z.2)‖ ≤ ‖(3:ℝ)+1/(1+z.1 0+a z.2)‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < (3:ℝ)+1/(1+z.1 0+a z.2) by positivity), abs_le, one_div]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
    rw [Real.log_inv] at hl
    constructor <;> linarith [Real.log_le_sub_one_of_pos hn, inv_pos.mpr hn]
  have constW (c : ℝ) : IsWeakGrad Ω (fun _ => c) (fun _ _ => 0) :=
    weak (fun _ => c) (fun _ => 0) continuousOn_const (fun y _ => hasDerivAt_const _ _)
  have constT (k : ℝ → ℝ) (hk : MemLp k 2 ν) : InL2H1 Ω 1 (fun _ t => k t) := by
    unfold InL2H1 HasL2H1Grad
    rw [prod]
    refine ⟨fun _ _ _ => 0, ?_, fun _ => memLp_const _, Filter.Eventually.of_forall (fun t => constW _)⟩
    exact hk.comp_snd μ
  have da (t : ℝ) (ht : t < 1) : HasDerivAt a (-b t) t := by
    have H := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := (2/3:ℝ))
      (Or.inl (show 1-t ≠ 0 by linarith))
    unfold b
    convert H using 1
    norm_num
  have du (x : X) (hx' : x ∈ Ω) (t : ℝ) (ht : t < 1) :
      HasDerivAt (u x) (-(b t * g 0 x t)) t := by
    have hpos : 0 < 1+x 0+a t := by linarith [((hx x).mp hx').1, ha t ht]
    have H := ((da t ht).const_add (1+x 0)).log hpos.ne'
    change HasDerivAt _ (-(b t * (1/(1+x 0+a t)))) _
    convert H using 1
    ring
  have cb (t : ℝ) (ht : t < 1) : ContinuousAt b t := by
    unfold b
    exact continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id' t)).rpow_const
      (Or.inl (show 1-t ≠ 0 by linarith)))
  have cg (x : X) (hx' : x ∈ Ω) (t : ℝ) (ht : t < 1) : ContinuousAt (g 0 x) t := by
    have hpos : 0 < 1+x 0+a t := by linarith [((hx x).mp hx').1, ha t ht]
    exact continuousAt_const.div (continuousAt_const.add (da t ht).continuousAt) hpos.ne'
  have var : SatisfiesIntegratedVarForm Ω 1 (fun x => u x 0) (fun _ _ => 0) V u g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    intro v hv
    let ρ := volume.restrict (Ioo (0:ℝ) t)
    have H : Integrable (Function.uncurry (fun x s => (b s * g 0 x s) * v x)) (μ.prod ρ) := by
      have iv := hv.choose_spec.1.integrable (by norm_num)
      have ib : Integrable b ρ := (hb.integrable (by norm_num)).mono_measure
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2.le) le_rfl)
      have A := iv.mul_prod ib
      have B : Integrable (fun z : X × ℝ => g 0 z.1 z.2 * (v z.1 * b z.2)) (μ.prod ρ) := by
        apply A.bdd_mul (c := 1/a t) (by apply Measurable.aestronglyMeasurable; unfold g; fun_prop)
        unfold ρ
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (hΩ.prod measurableSet_Ioo)] with z hz
        have hle : a t ≤ a z.2 := Real.rpow_le_rpow (by linarith [ht.2])
          (by linarith [hz.2.2]) (by norm_num)
        have hpos : a t ≤ 1+z.1 0+a z.2 := by linarith [((hx _).mp hz.1).1]
        change ‖1/(1+z.1 0+a z.2)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr ((ha t ht.2).trans_le hpos))]
        exact one_div_le_one_div_of_le (ha t ht.2) hpos
      apply B.congr
      exact Filter.Eventually.of_forall (fun z => by dsimp [Function.uncurry]; ring)
    simp only [Fin.sum_univ_one, zero_mul, integral_zero, add_zero]
    change _ = -(∫ s, ∫ x, b s * g 0 x s * v x ∂μ ∂ρ)
    rw [← integral_integral_swap H, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hΩ] with x hx'
    have hh (s : ℝ) (hs : s ∈ uIcc (0:ℝ) t) : s < 1 := by
      rw [uIcc_of_le ht.1.le] at hs
      exact hs.2.trans_lt ht.2
    have H' := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (f := u x) (f' := fun s => -(b s * g 0 x s))
      (fun s hs => du x hx' s (hh s hs))
      (ContinuousOn.intervalIntegrable (fun s hs =>
        ((cb s (hh s hs)).mul (cg x hx' s (hh s hs))).neg.continuousWithinAt))
    rw [intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo, integral_neg] at H'
    rw [← H', neg_mul, integral_mul_const]
  have grad : HasL2H1Grad Ω 1 u g := by
    unfold HasL2H1Grad
    rw [prod]
    refine ⟨lu, fun _ => lg, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hs t ht.2
  obtain ⟨G, _, hG, htest⟩ := claim 1 le_rfl 1 1 zero_lt_one zero_lt_one
    (fun x => u x 0) (fun _ _ => 0) V u g ⟨_,hs 0 zero_lt_one⟩
    (constT _ (memLp_const _)) (fun _ => constT b hb) grad var
  rw [prod] at hG
  let D := fun (x : X) (t : ℝ) => -(b t * g 0 x t)
  have iD : Integrable (Function.uncurry D) (μ.prod ν) :=
    ((hb.comp_snd μ).integrable_mul lg).neg
  have slice (x : X) (h : x ∈ Ω) : MemLp (D x) 2 ν := by
    have hp : 0 < 1+x 0 := by linarith [((hx x).mp h).1]
    refine (hb.const_mul (1/(1+x 0))).mono (by unfold D b g; apply Measurable.aestronglyMeasurable; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hq : 0 < 1+x 0+a t := add_pos hp (ha t ht.2)
    change ‖-(b t * (1/(1+x 0+a t)))‖ ≤ ‖1/(1+x 0)*b t‖
    rw [norm_neg, norm_mul, norm_mul (1/(1+x 0)) (b t), mul_comm, Real.norm_eq_abs (1 / _),
      Real.norm_eq_abs (1 / _), abs_of_pos (one_div_pos.mpr hq), abs_of_pos (one_div_pos.mpr hp)]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp (le_add_of_nonneg_right
      (ha t ht.2).le)) (norm_nonneg _)
  let F := fun (x : X) t => G x t - D x t
  have iG := hG.integrable (by norm_num)
  have iF : Integrable (Function.uncurry F) (μ.prod ν) := iG.sub iD
  have iU := lu.integrable (by norm_num)
  have mult (K : X → ℝ → ℝ) (iK : Integrable (Function.uncurry K) (μ.prod ν))
      (ψ : ℝ → ℝ) (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
      Integrable (Function.uncurry (fun x t => K x t * ψ t)) (μ.prod ν) := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
    exact iK.mul_bdd (g := fun z => ψ z.2) (c := C)
      (hc.comp continuous_snd).aestronglyMeasurable (Filter.Eventually.of_forall fun z => hC z.2)
  have swap (K : X → ℝ → ℝ) (iK : Integrable (Function.uncurry K) (μ.prod ν))
      (w : X → ℝ) (hc : Continuous w) (hk : HasCompactSupport w) :
      (∫ t, ∫ x, K x t * w x ∂μ ∂ν) = ∫ x, (∫ t, K x t ∂ν) * w x ∂μ := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
    have H : Integrable (Function.uncurry (fun x t => K x t * w x)) (μ.prod ν) :=
      iK.mul_bdd (g := fun z : X × ℝ => w z.1) (c := C)
        (hc.comp continuous_fst).aestronglyMeasurable (Filter.Eventually.of_forall fun z => hC z.1)
    rw [← integral_integral_swap H]
    simp_rw [integral_mul_const]
  let Test := fun ψ : ℝ → ℝ => ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 1
  have zeroTest (ψ : ℝ → ℝ) (hψ : Test ψ) :
      ∀ᵐ x ∂μ, (∫ t, F x t * ψ t ∂ν) = 0 := by
    obtain ⟨hc,hk,hsupp⟩ := hψ
    have hz (t : ℝ) (h : t ∉ Ioo (0:ℝ) 1) : ψ t = 0 := by
      by_contra hn
      exact h (hsupp (subset_tsupport ψ hn))
    have ih := mult F iF ψ hc.continuous hk
    have ig := mult G iG ψ hc.continuous hk
    have ider := mult D iD ψ hc.continuous hk
    have iu := mult u iU (deriv ψ) (hc.continuous_deriv (by simp)) hk.deriv
    have ho : IsOpen Ω := by
      rw [show Ω = (fun x : X => x 0) ⁻¹' Ioo (-1) 1 from Set.ext hx]
      exact isOpen_Ioo.preimage (continuous_apply _)
    apply (ae_restrict_iff' hΩ).mpr
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact (show IntegrableOn (fun x => ∫ t, F x t * ψ t ∂ν) Ω volume from
        ih.integral_prod_left).locallyIntegrableOn
    intro w hw kw sw
    have H := htest ψ w hc hk hsupp hw kw sw
    rw [swap _ iu w hw.continuous kw, swap _ ig w hw.continuous kw] at H
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (by
      intro x h
      have hw0 : w x = 0 := by
        by_contra hn
        exact h (sw (subset_tsupport w hn))
      rw [hw0, zero_smul])]
    have hj : (∫ x, (∫ t, G x t * ψ t ∂ν) * w x ∂μ) +
        (∫ x, (∫ t, u x t * deriv ψ t ∂ν) * w x ∂μ) = 0 := by rw [H, add_neg_cancel]
    obtain ⟨C,hC⟩ := kw.exists_bound_of_continuous hw.continuous
    erw [← integral_add (ig.integral_prod_left.mul_bdd hw.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)) (iu.integral_prod_left.mul_bdd hw.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hC))] at hj
    refine Eq.trans (integral_congr_ae ?_) hj
    filter_upwards [ae_restrict_mem hΩ, ig.prod_right_ae, ider.prod_right_ae] with x hx' h1 h2
    have hu : ContinuousOn (u x) (uIcc 0 1) := by
      have hp : 0 < 1+x 0 := by linarith [((hx x).mp hx').1]
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hn : 0 < 1+x 0 + a t := add_pos_of_pos_of_nonneg hp
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2) _)
      have ca : Continuous a := by unfold a; fun_prop (disch := norm_num)
      exact (continuousAt_const.add (ca.continuousAt)).log hn.ne' |>.continuousWithinAt
    have J := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u' := D x) (v' := deriv ψ) hu hc.continuous.continuousOn
      (by rw [min_eq_left zero_le_one, max_eq_right zero_le_one]; exact fun t ht => du x hx' t ht.2)
      (fun t _ => (hc.differentiable (by simp) t).hasDerivAt)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr ((slice x hx').integrable (by norm_num)))
      ((hc.continuous_deriv (by simp)).intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, hz 1 (by simp), hz 0 (by simp),
      mul_zero, mul_zero, sub_zero, zero_sub] at J
    change w x * (∫ t, (G x t - D x t) * ψ t ∂ν) =
      (∫ t, G x t * ψ t ∂ν) * w x + (∫ t, u x t * deriv ψ t ∂ν) * w x
    simp_rw [sub_mul]
    erw [integral_sub h1 h2, J]
    dsimp [Function.uncurry, ν]
    ring
  let A := {v : Lp ℝ 2 ν | ∃ ψ : ℝ → ℝ, Test ψ ∧ (v : ℝ → ℝ) =ᵐ[ν] ψ}
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨S,hS,dS⟩ := TopologicalSpace.exists_countable_dense A
  have pair (v : A) : ∀ᵐ x ∂μ, (∫ t, F x t * v.val t ∂ν) = 0 := by
    obtain ⟨ψ,hψ,hv⟩ := v.property
    filter_upwards [zeroTest ψ hψ] with x h
    refine Eq.trans (integral_congr_ae ?_) h
    filter_upwards [hv] with t ht
    rw [ht]
  have equal : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, G x t = D x t := by
    filter_upwards [(ae_ball_iff hS).mpr (fun v _ => pair v), hG.integrable_sq.prod_right_ae,
      hG.1.prodMk_left, ae_restrict_mem hΩ] with x hp hi' hm hx'
    have hGx : MemLp (G x) 2 ν := (memLp_two_iff_integrable_sq hm).mpr hi'
    have hFx : MemLp (F x) 2 ν := hGx.sub (slice x hx')
    let L := fun v : A => inner ℝ (hFx.toLp (F x)) v.val
    have link (v : A) : L v = ∫ t, F x t * v.val t ∂ν := by
      unfold L
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hFx.coeFn_toLp] with t ht
      rw [Real.inner_apply, ht]
    have hL : ∀ v : A, L v = 0 := by
      have hc : Continuous L := continuous_const.inner continuous_subtype_val
      exact fun v => closure_minimal (t := {v | L v = 0})
        (fun w hw => (link w).trans (hp w hw)) (isClosed_eq hc continuous_const) (dS v)
    suffices ∀ᵐ t ∂ν, F x t = 0 by
      filter_upwards [this] with t ht using sub_eq_zero.mp ht
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    · exact (show IntegrableOn (F x) (Ioo 0 1) volume from
        hFx.integrable (by norm_num)).locallyIntegrableOn
    intro ψ hc hk hs'
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc.continuous
    have lp : MemLp ψ 2 ν := MemLp.of_bound hc.continuous.aestronglyMeasurable C
      (Filter.Eventually.of_forall hC)
    let v : A := ⟨lp.toLp ψ, ψ, ⟨hc,hk,hs'⟩, lp.coeFn_toLp⟩
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 1) (by
      intro t ht
      have h0 : ψ t = 0 := by
        by_contra hn
        exact ht (hs' (subset_tsupport ψ hn))
      rw [h0, zero_smul])]
    refine Eq.trans (integral_congr_ae ?_) ((link v).symm.trans (hL v))
    filter_upwards [lp.coeFn_toLp] with t ht
    change ψ t * F x t = F x t * (lp.toLp ψ) t
    rw [ht, mul_comm]
  have sqD : Integrable (fun z : X × ℝ => (D z.1 z.2)^2) (μ.prod ν) := by
    apply (integrable_prod_iff (by unfold D b g; apply Measurable.aestronglyMeasurable; fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem hΩ] with x hx'
      exact (slice x hx').integrable_sq
    · apply hG.integrable_sq.integral_norm_prod_left.congr
      filter_upwards [equal] with x h
      apply integral_congr_ae
      filter_upwards [h] with t ht
      dsimp [Function.uncurry]
      rw [ht]
  have energy : Integrable (fun t => (b t)^2 * ((a t)⁻¹ - (2+a t)⁻¹)) ν := by
    apply sqD.integral_prod_right.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp only [D, neg_sq, mul_pow, integral_const_mul, intsq t ht.2]
  have low : Integrable (fun t => (b t)^2 * (2+a t)⁻¹) ν := by
    apply hb.integrable_sq.mono' (by unfold b a; apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h := ha t ht.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀ (by linarith))
  have bad : Integrable (fun t : ℝ => (1-t)^(-4/3:ℝ)) ν := by
    apply ((energy.add low).const_mul (9/4:ℝ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
    simp only [Pi.add_apply, mul_sub, sub_add_cancel]
    unfold b a
    rw [mul_pow, ← Real.rpow_mul_natCast h, ← Real.rpow_neg h, mul_assoc ((2/3:ℝ)^2),
      ← Real.rpow_add (sub_pos.mpr ht.2)]
    norm_num
    ring
  have int := ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr bad).comp_sub_left 1
  simp only [sub_zero, sub_self, sub_sub_cancel] at int
  have contra := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-4/3:ℝ)) zero_lt_one).mp
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp int.symm)
  norm_num at contra
