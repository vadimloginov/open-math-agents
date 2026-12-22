import OMAStatements.S_mo_304878
import Mathlib
-- ID: mo-304878
-- UTC: 2026-12-22T23:20:06Z
-- SHA: 2ed695eab6caaee023c6775a15dd76085ccf0c81
-- Model: GPT-6

open MeasureTheory Set Filter OMA.S_mo_304878
set_option maxHeartbeats 16000000 in
theorem OMA.solution : type_of% @OMA.S_mo_304878.main := by
  intro n hn V hV
  dsimp only
  let G := fun (u : Space n → ℝ) (x : Space n) =>
    ∑ i : Fin n, (fderiv ℝ u x (Pi.single i 1)) ^ 2
  let E := fun (u : Space n → ℝ) (x : Space n) => G u x + V x * u x ^ 2
  let M := fun (R : ℝ) (u : Space n → ℝ) => ∫ x in cube n R, u x ^ 2
  let I := fun (R : ℝ) (u : Space n → ℝ) => ∫ x in cube n R, E u x
  let N := fun R => energy R V (fun _ => True)
  let D := fun R => energy R V (dirichlet R)
  have cp (R : ℝ) : IsCompact (cube n R) := isCompact_Icc
  have intC {f : Space n → ℝ} (hf : Continuous f) (R : ℝ) :
      IntegrableOn f (cube n R) := hf.continuousOn.integrableOn_compact (cp R)
  have cg {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (G u) := by
    have := hu.continuous_fderiv (by decide)
    unfold G
    fun_prop
  have ce {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (E u) :=
    (cg hu).add (hV.mul (hu.continuous.pow 2))
  have low {R a : ℝ} (ha : ∀ x ∈ cube n R, a ≤ V x)
      {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) : a * M R u ≤ I R u := by
    unfold I M
    rw [← integral_const_mul]
    apply setIntegral_mono_on (intC (continuous_const.mul (hu.continuous.pow 2)) R)
      (intC (ce hu) R) (cp R).measurableSet
    intro x hx
    exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (mul_le_mul_of_nonneg_right (ha x hx) (sq_nonneg _))
  have trial {R : ℝ} {B : (Space n → ℝ) → Prop} {u : Space n → ℝ}
      (hu : ContDiff ℝ 1 u) (hb : B u) (hm : 0 < M R u) :
      energy R V B ≤ I R u / M R u := by
    obtain ⟨a, ha⟩ := (cp R).bddBelow_image hV.continuousOn
    unfold energy
    refine csInf_le ?_ ⟨u, hu, hb, hm, rfl⟩
    refine ⟨a, ?_⟩
    rintro e ⟨v,hv,_,hp,rfl⟩
    exact (le_div_iff₀ hp).mpr (low (fun x hx => ha ⟨x,hx,rfl⟩) hv)
  have constM {R : ℝ} (hr : 0 < R) : 0 < M R (fun _ => 1) := by
    simp [M,cube,Measure.real,Real.volume_Icc_pi, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : 0 ≤ R + R)]
    apply pow_pos
    linarith
  have per (R : ℝ) : periodic R (fun _ : Space n => 1) := fun _ _ _ _ => rfl
  have perD {R : ℝ} {u : Space n → ℝ} (hu : dirichlet R u) : periodic R u := by
    intro x hx i hi
    rw [hu x hx ⟨i,Or.inl hi⟩]
    apply hu _ _ ⟨i,Or.inr (Function.update_self ..)⟩
    constructor
    · intro j
      by_cases hj : j = i
      · subst j; simpa using hi.symm.trans_le (hx.2 i)
      · simpa [Function.update_of_ne hj] using hx.1 j
    · intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [Function.update_of_ne hj] using hx.2 j
  let K := fun R : ℝ => (n : ℝ) * (Real.pi / (2 * R)) ^ 2
  -- The product cosine has mass R^n. Each derivative replaces one cosine by a sine.
  have wave {R : ℝ} (hr : 0 < R) :
      ∃ u : Space n → ℝ, ContDiff ℝ 1 u ∧ dirichlet R u ∧ M R u = R ^ n ∧
        (∫ x in cube n R, G u x) = K R * R ^ n ∧ ∀ x, u x ^ 2 ≤ 1 := by
    let k := Real.pi / (2 * R)
    have hk : 0 < k := by unfold k; positivity
    have kr : R * k = Real.pi / 2 := by unfold k; field_simp
    let c := fun x : ℝ => Real.cos (x * k)
    let s := fun x : ℝ => Real.sin (x * k)
    let u := fun x : Space n => ∏ i, c (x i)
    have cu : ContDiff ℝ 1 u := by unfold u c; fun_prop
    have ic : (∫ x in Icc (-R) R, c x ^ 2) = R := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
        intervalIntegral.integral_comp_mul_right (fun x => Real.cos x ^ 2) hk.ne',
        integral_cos_sq, neg_mul, kr, Real.cos_neg, Real.cos_pi_div_two, smul_eq_mul]
      field_simp
      linarith
    have iss : (∫ x in Icc (-R) R, s x ^ 2) = R := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
        intervalIntegral.integral_comp_mul_right (fun x => Real.sin x ^ 2) hk.ne',
        integral_sin_sq, neg_mul, kr, Real.cos_neg, Real.cos_pi_div_two, smul_eq_mul]
      field_simp
      linarith
    have prod (f : Fin n → ℝ → ℝ) (hf : ∀ i, (∫ x in Icc (-R) R, f i x ^ 2) = R) :
        (∫ x in cube n R, (∏ i, f i (x i)) ^ 2) = R ^ n := by
      simp only [← Finset.prod_pow]
      rw [cube, ← pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
        integral_fintype_prod_eq_prod (fun i x => f i x ^ 2)]
      simp [hf]
    refine ⟨u,cu,?_,prod (fun _ => c) (fun _ => ic),?_,?_⟩
    · rintro x hx ⟨i,hi⟩
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rcases hi with h|h <;> simp [c,h,kr]
    · have diff (x : Space n) (i : Fin n) :
          (fderiv ℝ u x (Pi.single i 1)) ^ 2 =
            k ^ 2 * (∏ j, (if j = i then s else c) (x j)) ^ 2 := by
        have hd := HasFDerivAt.finsetProd (u := Finset.univ)
          (g := fun j (y : Space n) => c (y j))
          (g' := fun j => -s (x j) • (k • ContinuousLinearMap.proj j))
          (x := x) (fun j _ => ((hasFDerivAt_apply (𝕜 := ℝ) j x).mul_const k).cos)
        unfold u
        rw [hd.fderiv, sum_apply, Finset.sum_eq_single i,
          ← Finset.mul_prod_erase _ (fun j => (if j = i then s else c) (x j)) (Finset.mem_univ i)]
        · have e : (∏ j ∈ Finset.univ.erase i, (if j = i then s else c) (x j)) =
              ∏ j ∈ Finset.univ.erase i, c (x j) :=
            Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.mem_erase.mp hj).1]
          rw [e]
          simp
          ring
        · intro j _ hj
          simp [Pi.single_eq_of_ne hj]
        · simp
      unfold G
      rw [integral_finsetSum _ (fun i _ => intC (by
        have := cu.continuous_fderiv (by decide)
        fun_prop) R)]
      simp_rw [diff, integral_const_mul]
      have vi (i : Fin n) := prod (fun j => if j = i then s else c)
        (fun j => by by_cases h : j = i <;> simp [h,ic,iss])
      simp [vi,K,k,mul_assoc]
    · intro x
      unfold u
      rw [← Finset.prod_pow]
      exact Finset.prod_le_one (fun i _ => sq_nonneg _) (fun i _ => Real.cos_sq_le_one _)
  have order (R : ℝ) (hr : 0 < R) :
      N R ≤ energy R V (periodic R) ∧ energy R V (periodic R) ≤ D R := by
    obtain ⟨w,hw,hd,hm,_⟩ := wave hr
    constructor
    · refine le_csInf ⟨_,_,contDiff_const,per R,constM hr,rfl⟩ ?_
      rintro e ⟨u,hu,_,hp,rfl⟩
      exact trial (B := fun _ => True) hu trivial hp
    · refine le_csInf ⟨_,w,hw,hd,by change 0 < M R w; rw [hm]; positivity,rfl⟩ ?_
      rintro e ⟨u,hu,hb,hp,rfl⟩
      exact trial (B := periodic R) hu (perD hb) hp
  have cmp {R b : ℝ} {u : Space n → ℝ} (hu : ContDiff ℝ 1 u)
      {f : Space n → ℝ} (hf : IntegrableOn f (cube n R))
      (hb : ∀ x ∈ cube n R, V x * u x ^ 2 ≤ b * u x ^ 2 + f x) :
      I R u ≤ (∫ x in cube n R, G u x) + (b * M R u + ∫ x in cube n R, f x) := by
    have ib : IntegrableOn (fun x => b * u x ^ 2) (cube n R) := intC (continuous_const (y := b) |>.mul (hu.continuous.pow 2)) R
    have ig := intC (cg hu) R
    unfold I M
    have ia : IntegrableOn (fun x => b * u x ^ 2 + f x) (cube n R) volume := ib.add hf
    rw [← integral_const_mul, ← integral_add ib hf, ← integral_add ig ia]
    exact setIntegral_mono_on (intC (ce hu) R) (ig.add (ib.add hf)) (cp R).measurableSet
      (fun x hx => add_le_add_right (hb x hx) _)
  have bd (R a b : ℝ) (hr : 0 < R) (h : ∀ x ∈ cube n R, a ≤ V x ∧ V x ≤ b) :
      energy R V (periodic R) - N R ≤ b - a ∧ D R - N R ≤ K R + (b - a) := by
    have an : a ≤ N R := by
      refine le_csInf ⟨_,(fun _ => 1),contDiff_const,trivial,constM hr,rfl⟩ ?_
      rintro e ⟨u,hu,hb,hp,rfl⟩
      exact (le_div_iff₀ hp).mpr (low (fun x hx => (h x hx).1) hu)
    have aux {u : Space n → ℝ} (hu : ContDiff ℝ 1 u) :
        I R u ≤ (∫ x in cube n R, G u x) + b * M R u := by
      simpa using cmp (R := R) (b := b) hu (intC (continuous_const (y := (0 : ℝ))) R)
        (fun x hx => by simpa using mul_le_mul_of_nonneg_right (h x hx).2 (sq_nonneg (u x)))
    constructor
    · refine sub_le_sub ?_ an
      refine (trial (B := periodic R) contDiff_const (per R) (constM hr)).trans
        ((div_le_iff₀ (constM hr)).mpr ?_)
      simpa [G] using aux (u := fun _ => 1) contDiff_const
    · obtain ⟨w,hw,hd,hm,hg,_⟩ := wave hr
      have hp : 0 < M R w := hm.symm ▸ pow_pos hr n
      rw [← add_sub_assoc]
      refine sub_le_sub ((trial (B := dirichlet R) hw hd hp).trans ((div_le_iff₀ hp).mpr ?_)) an
      rw [add_mul,hm,← hg,← hm]
      exact aux hw
  refine ⟨order,bd,?_⟩
  intro L hL
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := ε / 6
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (show {x | dist (V x) L < d} ∈ cocompact (Space n) from Metric.tendsto_nhds.mp hL d hd) 0
  let S := Metric.closedBall (0 : Space n) r
  have far (x : Space n) (hx : x ∉ S) : L - d ≤ V x ∧ V x ≤ L + d := by
    have h : dist (V x) L < d := hr hx
    rw [Real.dist_eq, abs_lt] at h
    constructor <;> linarith
  -- The potential excess is dominated by a fixed integrable function on the exceptional ball.
  have upper : ∀ᶠ R in atTop, D R ≤ L + 3*d := by
    have cs : IsCompact S := isCompact_closedBall _ _
    let f := S.indicator (fun x => |V x - (L + d)|)
    have fi : Integrable f volume :=
      ((hV.sub continuous_const).abs.continuousOn.integrableOn_compact cs).integrable_indicator cs.measurableSet
    have fn (x) : 0 ≤ f x := indicator_nonneg (fun _ _ => abs_nonneg _) x
    have kt : Tendsto K atTop (nhds 0) := by
      have t := ((show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).const_div_atTop (Real.pi / 2)).pow 2
      simpa [K,div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using t.const_mul (n : ℝ)
    filter_upwards [eventually_gt_atTop (0 : ℝ), kt.eventually (gt_mem_nhds hd),
      ((tendsto_pow_atTop (α := ℝ) hn.ne').const_div_atTop (∫ x, f x)).eventually
        (gt_mem_nhds hd)] with R hR hK hF
    obtain ⟨w,hw,hb,hm,hg,hw1⟩ := wave hR
    have hp : 0 < M R w := by rw [hm]; positivity
    refine (trial (B := dirichlet R) hw hb hp).trans ((div_le_iff₀ hp).mpr ?_)
    refine (cmp (b := L+d) hw fi.integrableOn ?_).trans ?_
    · intro x _
      by_cases hx : x ∈ S
      · have h := mul_le_mul_of_nonneg_right (le_abs_self (V x - (L+d))) (sq_nonneg (w x))
        have g := mul_le_of_le_one_right (abs_nonneg (V x - (L+d))) (hw1 x)
        simp only [f, indicator_of_mem hx]
        linarith only [h,g]
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (far x hx).2 (sq_nonneg _)) (fn x)
    · rw [hg,hm]
      have hp' := pow_pos hR n
      have a := (div_lt_iff₀ hp').mp hF
      have b := setIntegral_le_integral (s := cube n R) fi (Eventually.of_forall fn)
      linarith only [a,b,mul_lt_mul_of_pos_right hK hp']
  -- Scale a fixed angle to the cube. Its sine cuts off the boundary and its cosine vanishes on S.
  let b : ContDiffBump (0 : Space n) := ⟨1/2,1,by norm_num,by norm_num⟩
  let a := fun x => b x * (Real.pi / 2)
  have ca : ContDiff ℝ 1 a := (show ContDiff ℝ 1 (⇑b) from b.contDiff).mul contDiff_const
  have sa : HasCompactSupport a := b.hasCompactSupport.mul_right
  obtain ⟨C,hC⟩ := (sa.fderiv ℝ).exists_bound_of_continuous (ca.continuous_fderiv (by decide))
  have small : Tendsto (fun R : ℝ => (n : ℝ) * (R⁻¹ * C)^2) atTop (nhds 0) := by
    simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const C).pow 2).const_mul (n : ℝ)
  filter_upwards [upper, eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (2*r),
    small.eventually (gt_mem_nhds hd)] with R hD hR hrr herr
  let z := fun x : Space n => R⁻¹ • x
  let t := a ∘ z
  have ct : ContDiff ℝ 1 t := ca.comp (by unfold z; fun_prop)
  have nz (x : Space n) : ‖z x‖ = R⁻¹ * ‖x‖ := by
    simp [z,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  have te (x : Space n) : G t x ≤ d := by
    have hz : HasFDerivAt z (R⁻¹ • ContinuousLinearMap.id ℝ (Space n)) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).const_smul R⁻¹
    have dt := ((ca.differentiable (by decide) (z x)).hasFDerivAt.comp x hz).fderiv
    calc
      G t x ≤ ∑ _i : Fin n, (R⁻¹ * C)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply sq_le_sq.mpr
        rw [← Real.norm_eq_abs, show fderiv ℝ t x = _ from dt, ContinuousLinearMap.comp_apply]
        refine ((fderiv ℝ a (z x)).le_opNorm _).trans ?_
        simp only [smul_apply,ContinuousLinearMap.id_apply,norm_smul,
          Pi.norm_single, norm_one,mul_one,Real.norm_eq_abs,abs_inv,abs_of_pos hR]
        exact (mul_le_mul_of_nonneg_right (hC (z x)) (by positivity : 0 ≤ R⁻¹)).trans
          (by rw [mul_comm]; exact le_abs_self _)
      _ ≤ d := by simpa using herr.le
  have inner (x : Space n) (hx : x ∈ S) : Real.cos (t x) = 0 := by
    have h : ‖x‖ ≤ r := by simpa [S,Metric.mem_closedBall] using hx
    have hb : z x ∈ Metric.closedBall 0 b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, nz, inv_mul_le_iff₀ hR]
      change ‖x‖ ≤ R * (1/2)
      linarith
    simp [t,a,b.one_of_mem_closedBall hb]
  have outer (x : Space n) (hx : ∃ i, x i = -R ∨ x i = R) : Real.sin (t x) = 0 := by
    obtain ⟨i,hi⟩ := hx
    have hb : b.rOut ≤ dist (z x) 0 := by
      rw [dist_zero_right,nz,le_inv_mul_iff₀ hR]
      apply le_trans _ (norm_le_pi_norm x i)
      change R * 1 ≤ ‖x i‖
      rcases hi with h|h <;> simp [h,abs_of_pos hR]
    simp [t,a,b.zero_of_le_dist hb]
  have lb : D R - 5*d ≤ N R := by
    refine le_csInf ⟨_,(fun _ => 1),contDiff_const,trivial,constM hR,rfl⟩ ?_
    rintro e ⟨u,hu,_,hp,rfl⟩
    change D R - 5*d ≤ I R u / M R u
    apply (le_div_iff₀ hp).mpr
    let v := fun x => Real.sin (t x) * u x
    have cv : ContDiff ℝ 1 v := ct.sin.mul hu
    have bv : dirichlet R v := fun x _ hx => by simp [v, outer x hx]
    -- Allow the cut-off function to have zero mass, without dividing by its mass.
    have dv : D R * M R v ≤ I R v := by
      by_cases h : 0 < M R v
      · exact (le_div_iff₀ h).mp (trial (B := dirichlet R) cv bv h)
      have h0 := le_antisymm (not_lt.mp h) (show 0 ≤ M R v from integral_nonneg fun x => sq_nonneg _)
      obtain ⟨m,hm⟩ := (cp R).bddBelow_image hV.continuousOn
      have g := low (R := R) (a := m) (fun x hx => hm ⟨x,hx,rfl⟩) cv
      simpa only [h0,mul_zero] using g
    have point (x : Space n) :
        E v x - D R * v x ^ 2 ≤ E u x - (D R - 5*d) * u x ^ 2 := by
      have trig := Real.sin_sq_add_cos_sq (t x)
      -- Discard the nonnegative square of the complementary derivative.
      have grad : G v x ≤ G u x + G t x * u x ^ 2 := by
        unfold G
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro i _
        have dt := (ct.differentiable (by decide) x).hasFDerivAt
        have du := (hu.differentiable (by decide) x).hasFDerivAt
        unfold v
        rw [(dt.sin.fun_mul du).fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul]
        let p := fderiv ℝ u x (Pi.single i 1)
        let q := fderiv ℝ t x (Pi.single i 1)
        change (Real.sin (t x)*p + u x*(Real.cos (t x)*q))^2 ≤ p^2 + q^2 * u x^2
        nlinarith only [sq_nonneg (Real.cos (t x)*p - Real.sin (t x)*u x*q),
          congrArg (fun y : ℝ => y * (p^2 + q^2 * u x^2)) trig]
      have pot : (D R - V x) * Real.cos (t x)^2 ≤ 4*d := by
        by_cases hx : x ∈ S
        · rw [inner x hx]; nlinarith only [hd]
        · exact (mul_le_mul_of_nonneg_right (by linarith only [hD,(far x hx).1] :
            D R - V x ≤ 4*d) (sq_nonneg _)).trans
            (mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one _))
      unfold E
      change G v x + V x * (Real.sin (t x) * u x)^2 - D R * (Real.sin (t x) * u x)^2 ≤ _
      have htr := congrArg (fun y : ℝ => y * ((V x - D R) * u x^2)) trig
      linarith only [grad, htr, mul_le_mul_of_nonneg_right pot (sq_nonneg (u x)),
        mul_le_mul_of_nonneg_right (te x) (sq_nonneg (u x))]
    have im (w : Space n → ℝ) (hw : ContDiff ℝ 1 w) (k : ℝ) :
        IntegrableOn (fun x => k * w x ^ 2) (cube n R) :=
      intC (continuous_const.mul (hw.continuous.pow 2)) R
    have cmp' : (∫ x in cube n R, E v x - D R * v x ^ 2) ≤
        ∫ x in cube n R, E u x - (D R - 5*d) * u x ^ 2 :=
      setIntegral_mono_on ((intC (ce cv) R).sub (im v cv _))
        ((intC (ce hu) R).sub (im u hu _)) (cp R).measurableSet (fun x _ => point x)
    rw [integral_sub (intC (ce cv) R) (im v cv _), integral_sub (intC (ce hu) R) (im u hu _),
      integral_const_mul, integral_const_mul] at cmp'
    exact sub_nonneg.mp ((sub_nonneg.mpr dv).trans cmp')
  change dist (D R - N R) 0 < ε
  rw [Real.dist_eq, sub_zero,abs_of_nonneg (sub_nonneg.mpr ((order R hR).1.trans (order R hR).2))]
  unfold d at lb
  linarith only [lb,he]
