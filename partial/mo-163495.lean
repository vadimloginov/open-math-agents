import OMAStatements.S_mo_163495
import Mathlib
-- ID: mo-163495
-- UTC: 2026-12-22T17:36:20Z
-- SHA: a5bf63c160a92883931ac073d7fd21ce4e3e5297
-- Model: GPT-6

open MeasureTheory OMA.S_mo_163495
open Set Filter Topology
open scoped ENNReal ContDiff
-- It remains to exclude an interior minimum for a continuous strict weak
-- supersolution of the heat equation tested against spatial bumps.
theorem OMA.partial_1
    (heat : ∀ (n : ℕ) (Ω : Set (Eucl n)) (t : ℝ) (z : ℝ × Eucl n)
      (W : ℝ × Eucl n → ℝ) (r δ : ℝ),
      IsOpen Ω → z ∈ Ioc 0 t ×ˢ Ω → 0 < r → 0 < δ →
      ContinuousOn W (Icc 0 t ×ˢ closure Ω) →
      (∀ w ∈ Metric.ball z r, 0 < w.1 ∧ w.2 ∈ Ω) →
      (∀ w ∈ Metric.ball z r, w.1 ≤ t → W z ≤ W w) →
      (∀ (s : ℝ), s ∈ Icc 0 t → ∀ ψ : Eucl n → ℝ, ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → (∀ y, 0 ≤ ψ y) → (∫ y in Ω, ψ y) = 1 →
        (∀ y ∈ tsupport ψ, (s,y) ∈ Metric.ball z r) →
        ∃ d : ℝ, HasDerivWithinAt (fun a => ∫ y in Ω, W (a,y) * ψ y) d (Icc 0 t) s ∧
          (∫ y in Ω, W (s,y) * (∑ i : Fin n,
            fderiv ℝ (fun w => fderiv ℝ ψ w (basisVec i)) y (basisVec i))) + δ ≤ d) →
      False) : type_of% @OMA.S_mo_163495.main := by
  have compare {E : Type} [MetricSpace E] [ProperSpace E]
      (C : Set E) (I : Set E) (z : E) (f b : E → ℝ)
      (cl : IsClosed C) (cf : ContinuousOn f C) (cb : Continuous b)
      (pos : ∀ q ∈ I, 0 < f q) (nn : ∀ q ∈ C, 0 ≤ f q)
      (bd : ∀ᶠ q in 𝓝 z, q ∈ C → q ∉ I → q ≠ z → b q < 0)
      (zero : b z = 0)
      (noMax : ∀ᶠ q in 𝓝 z, q ∈ I → ∀ e : ℝ, 0 < e → f q < e * b q →
        ¬ IsLocalMaxOn (fun w => e * b w - f w) C q) :
      ∃ e : ℝ, 0 < e ∧ ∀ᶠ q in 𝓝 z, q ∈ C → e * b q ≤ f q := by
    obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (bd.and noMax)
    let R := (Metric.sphere z (r/2) ∩ C) ∩ {q | 0 ≤ b q}
    have cr : IsCompact R := ((isCompact_sphere z _).inter_right cl).inter_right
      (isClosed_le continuous_const cb)
    have ri : R ⊆ I := by
      rintro q ⟨⟨hq,hc⟩,hb⟩
      change dist q z = r/2 at hq
      have h : q ∈ Metric.ball z r := Metric.mem_ball.mpr (by linarith)
      by_contra hn
      have ne : q ≠ z := by intro e; rw [e,dist_self] at hq; linarith
      exact (not_lt_of_ge hb) ((sub h).1 hc hn ne)
    have small : ∃ e : ℝ, 0 < e ∧ ∀ q ∈ R, e * b q ≤ f q := by
      by_cases h : R.Nonempty
      · have den : ∀ q ∈ R, 0 < b q + 1 := fun q hq => add_pos_of_nonneg_of_pos hq.2 one_pos
        obtain ⟨p,hp,hm⟩ := cr.exists_isMinOn h
          ((cf.mono (show R ⊆ C from fun _ a => a.1.2)).div
            (cb.add continuous_const).continuousOn (fun q hq => (den q hq).ne'))
        let e := f p / (b p + 1)
        have ep : 0 < e := div_pos (pos p (ri hp)) (den p hp)
        refine ⟨e,ep,fun q hq => ?_⟩
        have hle : e ≤ f q / (b q + 1) := hm hq
        have hmul := (le_div_iff₀ (den q hq)).mp hle
        linarith
      · exact ⟨1,one_pos,fun q hq => (h ⟨q,hq⟩).elim⟩
    obtain ⟨e,ep,es⟩ := small
    refine ⟨e,ep,?_⟩
    filter_upwards [Metric.ball_mem_nhds z (half_pos rp)] with q hq
    intro qc
    by_contra! hbad
    let B := Metric.closedBall z (r/2) ∩ C
    have qb : q ∈ B := ⟨Metric.ball_subset_closedBall hq,qc⟩
    obtain ⟨p,hp,hm⟩ := ((isCompact_closedBall z (r/2)).inter_right cl).exists_isMaxOn
      ⟨q,qb⟩ (((continuous_const (y := e)).mul cb).continuousOn.sub (cf.mono inter_subset_right))
    have top : e * b q - f q ≤ e * b p - f p := hm qb
    have gt : f p < e * b p := by linarith
    have bp : 0 < b p := pos_of_mul_pos_right (lt_of_le_of_lt (nn p hp.2) gt) ep.le
    have ip : dist p z < r/2 := by
      apply lt_of_le_of_ne (Metric.mem_closedBall.mp hp.1)
      intro heq
      exact gt.not_ge (es p ⟨⟨heq,hp.2⟩,bp.le⟩)
    have hp' := sub (show p ∈ Metric.ball z r from Metric.mem_ball.mpr (by linarith))
    have pi' : p ∈ I := by
      by_contra h
      exact bp.not_ge ((hp'.1 hp.2 h (by intro eq; rw [eq,zero] at bp; exact lt_irrefl _ bp)).le)
    apply hp'.2 pi' e ep gt
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr ip))] with w wc wb
    exact hm (show w ∈ B from ⟨Metric.ball_subset_closedBall wb,wc⟩)
  have reduce : ParabolicHopf → EllipticHopf := by
    intro hp n p inst Ω c U D H u du hn ho hs hc hw hr he hu
    have cu : ContinuousOn u (closure Ω) :=
      fun x hx => (hr.hasDeriv x hx).continuousWithinAt
    refine hp n p Ω c 1 (fun _ => U) (fun _ => D) (fun _ => H)
      (fun _ => u) (fun _ => du) hn ho hs hc one_pos contDiffOn_const
      (fun _ => continuousOn_const) (fun _ _ => continuousOn_const)
      (fun _ _ => hw) (fun _ _ => hr)
      (cu.comp continuous_snd.continuousOn (fun _ h => h.2))
      (hr.deriv_cont.comp continuous_snd.continuousOn (fun _ h => h.2))
      ?_ (fun _ _ => hu) 1 ⟨one_pos,le_rfl⟩
    intro t ht
    simp only [derivWithin_fun_const]
    filter_upwards [he, Lp.coeFn_zero ℝ p (volume.restrict Ω)] with x hx hz
    change (0 : LpOn p Ω) x = 0 at hz
    simpa only [Pi.zero_apply,hz,sub_zero] using hx
  suffices h : ParabolicHopf from ⟨reduce h,h⟩
  intro n p inst Ω c T U D H u du hn ho hs hc hT hU hD hH hw hr cu cd he hu t ht x hx ν hν
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
  obtain ⟨ρ,hρ,rfl⟩ := hν
  let v := ‖gradient ρ x‖⁻¹ • gradient ρ x
  let ray := fun r : ℝ => x + r • v
  have r0 : ray 0 = x := by simp [ray]
  have dr : 0 < fderiv ℝ ρ x v := by
    unfold v
    rw [map_smul, smul_eq_mul, ← inner_gradient_left, real_inner_self_eq_norm_sq]
    have hn' := norm_pos_iff.mpr hρ.gradient_ne
    positivity
  have lim : Tendsto (fun r => ρ (ray r) / r) (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ ρ x v)) := by
    have hh : HasDerivAt (fun r => ρ (ray r)) (fderiv ℝ ρ x v) 0 :=
      ((hρ.smooth.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt v)
    refine Tendsto.congr' ?_ ((hasDerivAt_iff_tendsto_slope_left_right.mp hh).2)
    filter_upwards with r
    simp only [slope_def_field,r0,hρ.zero,sub_zero]
  have rt : Tendsto ray (𝓝[>] (0:ℝ)) (𝓝 x) := by
    have h : Continuous ray := by unfold ray; fun_prop
    simpa only [r0] using h.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have inside : ∀ᶠ r in 𝓝[>] (0:ℝ), ray r ∈ Ω := by
    filter_upwards [rt.eventually hρ.local_eq, lim.eventually (lt_mem_nhds dr),
      self_mem_nhdsWithin] with r h hpos hr
    exact h.mpr ((div_pos_iff_of_pos_right hr).mp hpos)
  have limu : Tendsto (fun r => u t (ray r) / r) (𝓝[>] (0:ℝ)) (𝓝 (du t x v)) := by
    have h : HasDerivWithinAt (fun r => u t (ray r)) (du t x v) (Ioi 0) 0 := by
      apply HasDerivWithinAt.mono_of_mem_nhdsWithin
        (((hr t ht').hasDeriv x hx.1).hasLineDerivWithinAt v)
      exact inside.mono fun _ h => subset_closure h
    refine Tendsto.congr' ?_ ((hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp h)
    filter_upwards with r
    simp only [slope_def_field,r0,(hr t ht').boundary x hx,sub_zero]
  have nonneg : 0 ≤ du t x v := by
    apply ge_of_tendsto limu
    filter_upwards [inside,self_mem_nhdsWithin] with r h hr'
    exact div_nonneg (hu t ht' _ h).le (le_of_lt hr')
  let C := Icc 0 t ×ˢ closure Ω
  let I := Ioc 0 t ×ˢ Ω
  let f := fun q : ℝ × Eucl n => u q.1 q.2
  let b := fun (k : ℝ) (q : ℝ × Eucl n) =>
    ρ q.2 + k * (ρ q.2)^2 - ‖q.2 - x‖^2 - (q.1-t)^2
  suffices test : ∃ k : ℝ, ∀ᶠ q in 𝓝 (t,x), q ∈ I → ∀ e : ℝ, 0 < e → f q < e * b k q →
        ¬ IsLocalMaxOn (fun w => e * b k w - f w) C q by
    obtain ⟨k,hk⟩ := test
    have cl : IsClosed C := isClosed_Icc.prod isClosed_closure
    have cf : ContinuousOn f C := cu.mono fun q h => ⟨⟨h.1.1,h.1.2.trans ht.2⟩,h.2⟩
    have cb : Continuous (b k) := by
      have := hρ.smooth.continuous
      unfold b
      fun_prop
    have pos : ∀ q ∈ I, 0 < f q :=
      fun q h => hu _ ⟨h.1.1.le,h.1.2.trans ht.2⟩ _ h.2
    have nn : ∀ q ∈ C, 0 ≤ f q := by
      intro q hq
      have hq' : q.1 ∈ Icc 0 T := ⟨hq.1.1,hq.1.2.trans ht.2⟩
      by_cases h : q.2 ∈ Ω
      · exact (hu _ hq' _ h).le
      · exact le_of_eq ((hr _ hq').boundary _ ⟨hq.2,fun hi => h (interior_subset hi)⟩).symm
    have bd : ∀ᶠ q in 𝓝 (t,x), q ∈ C → q ∉ I → q ≠ (t,x) → b k q < 0 := by
      have st : ∀ᶠ q : ℝ × Eucl n in 𝓝 (t,x), 0 < q.1 :=
        continuous_fst.continuousAt.eventually (lt_mem_nhds ht.1)
      filter_upwards [st, continuous_snd.continuousAt.eventually (eventually_eventually_nhds.mpr hρ.local_eq)] with q hq eq
      intro qc qi ne
      have h : q.2 ∉ Ω := fun h => qi ⟨⟨hq,qc.1.2⟩,h⟩
      have rz : ρ q.2 = 0 := by
        apply le_antisymm (le_of_not_gt (fun h' => h (eq.self_of_nhds.mpr h')))
        have he : ∀ᶠ y in 𝓝 q.2, y ∈ Ω → 0 < ρ y := by
          exact eq.mono fun _ hy => hy.mp
        by_contra! hneg
        obtain ⟨y,hy,hy',hy''⟩ := mem_closure_iff_frequently.mp qc.2 |>.and_eventually
          (he.and (hρ.smooth.continuous.continuousAt.eventually (gt_mem_nhds hneg))) |>.exists
        exact (hy' hy).not_ge hy''.le
      simp only [b,rz,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
      by_cases hy : q.2 = x
      · have htne : q.1 ≠ t := fun htq => ne (Prod.ext htq hy)
        have := sq_pos_of_ne_zero (sub_ne_zero.mpr htne)
        nlinarith [sq_nonneg ‖q.2 - x‖]
      · have := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
        nlinarith [sq_nonneg (q.1-t)]
    obtain ⟨e,ep,hb⟩ := compare C I (t,x) f (b k) cl cf cb pos nn bd
      (by simp [b,hρ.zero]) hk
    have tr : Tendsto (fun r => (t,ray r)) (𝓝[>] (0:ℝ)) (𝓝 (t,x)) :=
      tendsto_const_nhds.prodMk_nhds rt
    have lr : Tendsto (fun r => b k (t,ray r) / r) (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ ρ x v)) := by
      have a : Tendsto (fun r => ρ (ray r)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        simpa [hρ.zero,Function.comp_def] using (hρ.smooth.continuous.tendsto x).comp rt
      have rr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      have ll := (lim.add ((a.mul lim).const_mul k)).sub (rr.mul_const (‖v‖^2))
      simp only [zero_mul,mul_zero,add_zero,sub_zero] at ll
      refine Tendsto.congr' ?_ ll
      filter_upwards [self_mem_nhdsWithin] with r hr'
      have rp : 0 < r := hr'
      simp only [b,ray,add_sub_cancel_left,sub_self,norm_smul,Real.norm_eq_abs,abs_of_pos rp]
      field_simp
      ring
    apply lt_of_lt_of_le (mul_pos ep dr)
    apply le_of_tendsto_of_tendsto (lr.const_mul e) limu
    filter_upwards [tr.eventually hb,inside,self_mem_nhdsWithin] with r h hi hp
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h ⟨⟨ht.1.le,le_rfl⟩,subset_closure hi⟩) (le_of_lt hp)
  let L := fun (g : Eucl n → ℝ) (y : Eucl n) =>
    ∑ i : Fin n, fderiv ℝ (fun w => fderiv ℝ g w (basisVec i)) y (basisVec i)
  suffices visc : ∀ (g : Eucl n → ℝ), ContDiff ℝ ∞ g →
      ∀ q ∈ I, ∀ e : ℝ, 0 < e →
      IsLocalMaxOn (fun w => e * (g w.2 - (w.1-t)^2) - f w) C q →
      e * (L g q.2 + 2 * (q.1-t)) + c q.2 * f q ≤ 0 by
    let a : Eucl n → ℝ := fun y => ρ y - ‖y - x‖^2
    have sa : ContDiff ℝ ∞ a := hρ.smooth.sub ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
    have ds (g : Eucl n → ℝ) (sg : ContDiff ℝ ∞ g) (i : Fin n) :
        ContDiff ℝ ∞ (fun w => fderiv ℝ g w (basisVec i)) :=
      (sg.fderiv_right (by simp)).clm_apply contDiff_const
    have dg (g : Eucl n → ℝ) (sg : ContDiff ℝ ∞ g) :
        Differentiable ℝ g := sg.differentiable (by simp)
    let k := (1 - L a x) / (2 * ‖gradient ρ x‖^2)
    let g : Eucl n → ℝ := fun y => a y + k * (ρ y * ρ y)
    have sg : ContDiff ℝ ∞ g := sa.add (contDiff_const.mul (hρ.smooth.mul hρ.smooth))
    have lap : L g x = 1 := by
      have form (i : Fin n) : (fun y => fderiv ℝ g y (basisVec i)) =
          fun y => fderiv ℝ a y (basisVec i) + (2*k) * (ρ y * fderiv ℝ ρ y (basisVec i)) := by
        funext y
        have h := dg ρ hρ.smooth y
        unfold g
        erw [fderiv_fun_add (dg a sa y) ((h.mul h).const_mul k),
          fderiv_const_mul (h.mul h),fderiv_fun_mul h h]
        simp only [add_apply,smul_apply,smul_eq_mul]
        ring
      have f2 (i : Fin n) :
          fderiv ℝ (fun w => fderiv ℝ g w (basisVec i)) x (basisVec i) =
          fderiv ℝ (fun w => fderiv ℝ a w (basisVec i)) x (basisVec i) +
            (2*k) * (gradient ρ x i)^2 := by
        have h := dg ρ hρ.smooth x
        have h' := dg _ (ds ρ hρ.smooth i) x
        erw [form,fderiv_fun_add (dg _ (ds a sa i) x) ((h.mul h').const_mul _),
          fderiv_const_mul (h.mul h'),fderiv_fun_mul h h']
        have ider : fderiv ℝ ρ x (basisVec i) = gradient ρ x i := by
          rw [← inner_gradient_left]
          unfold basisVec
          rw [EuclideanSpace.inner_single_right]
          simp
        simp only [add_apply,smul_apply,smul_eq_mul,
          hρ.zero,ider]
        ring
      unfold L
      simp_rw [f2]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← EuclideanSpace.real_norm_sq_eq]
      change L a x + 2*k * ‖gradient ρ x‖^2 = 1
      have hn' := norm_pos_iff.mpr hρ.gradient_ne
      unfold k
      field_simp
      ring
    have lc : Continuous (L g) := by
      apply continuous_finsetSum
      intro i _
      exact (ds _ (ds g sg i) i).continuous
    refine ⟨k,?_⟩
    have bg : b k = fun w => g w.2 - (w.1-t)^2 := by
      funext w
      dsimp [b,g,a]
      ring
    have cs : ContinuousWithinAt (fun q : ℝ × Eucl n => |c q.2| * b k q) C (t,x) :=
      ((hc.comp continuous_snd.continuousOn (show MapsTo Prod.snd C (closure Ω) from fun _ h => h.2)) (t,x) ⟨⟨ht.1.le,le_rfl⟩,hx.1⟩).abs.mul
        (by rw [bg]; have := sg.continuous; fun_prop)
    have cg : Continuous (fun q : ℝ × Eucl n => L g q.2 + 2 * (q.1-t)) := by fun_prop
    have gap : ∀ᶠ q in 𝓝[C] (t,x), |c q.2| * b k q < L g q.2 + 2 * (q.1-t) :=
      cs.tendsto.eventually_lt cg.continuousWithinAt.tendsto (by simp [b,hρ.zero,lap])
    filter_upwards [eventually_nhdsWithin_iff.mp gap] with q h
    intro qi e ep ef hm
    rw [bg] at hm
    have hi := visc g sg q qi e ep hm
    have pf : 0 < f q := hu _ ⟨qi.1.1.le,qi.1.2.trans ht.2⟩ _ qi.2
    have h1 := mul_lt_mul_of_pos_left (h ⟨⟨qi.1.1.le,qi.1.2⟩,subset_closure qi.2⟩) ep
    have h2 := mul_le_mul_of_nonneg_left ef.le (abs_nonneg (c q.2))
    have h3 := mul_le_mul_of_nonneg_right (neg_le_abs (c q.2)) pf.le
    linarith
  have weak (ψ : Eucl n → ℝ) (sψ : ContDiff ℝ ∞ ψ) (kψ : HasCompactSupport ψ)
      (inψ : tsupport ψ ⊆ Ω) (posψ : ∀ y, 0 ≤ ψ y) (s : ℝ) (hs : s ∈ Icc 0 T)
      (B : ℝ) (lb : ∀ y ∈ tsupport ψ, B ≤ c y * u s y) :
      ∃ d : ℝ, HasDerivWithinAt (fun r => ∫ y in Ω, u r y * ψ y) d (Icc 0 T) s ∧
        (∫ y in Ω, u s y * L ψ y) + B * (∫ y in Ω, ψ y) ≤ d := by
    let μ := volume.restrict Ω
    let q := (1 - p⁻¹)⁻¹
    have pq : p.HolderConjugate q := by
      rw [ENNReal.holderConjugate_iff]
      unfold q
      rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr inst.out)]
    have fq : Fact (1 ≤ q) := ⟨ENNReal.inv_le_one.mp (by unfold q; rw [inv_inv]; exact tsub_le_self)⟩
    have mψ : MemLp ψ q μ := sψ.continuous.memLp_of_hasCompactSupport kψ
    let J : LpOn p Ω →L[ℝ] ℝ :=
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p q).flip (mψ.toLp ψ)
    have j (V : LpOn p Ω) : J V = ∫ y in Ω, V y * ψ y := by
      unfold J
      rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [mψ.coeFn_toLp] with y hy
      simp [hy]
    have ju (r : ℝ) (rr : r ∈ Icc 0 T) : J (U r) = ∫ y in Ω, u r y * ψ y := by
      rw [j]
      apply integral_congr_ae
      filter_upwards [(hr r rr).ae_eq] with y hy
      rw [hy]
    let V := derivWithin U (Icc 0 T) s
    refine ⟨J V, ?_, ?_⟩
    · have h := (hU.differentiableOn (by simp) s hs).hasDerivWithinAt
      apply (J.hasFDerivAt.comp_hasDerivWithinAt s h).congr
      · exact fun r rr => (ju r rr).symm
      · exact (ju s hs).symm
    let P := fun i : Fin n => fun y => fderiv ℝ ψ y (basisVec i)
    let Q := fun i : Fin n => fun y => fderiv ℝ (P i) y (basisVec i)
    have sp (i : Fin n) : ContDiff ℝ ∞ (P i) :=
      (sψ.fderiv_right (by simp)).clm_apply contDiff_const
    have kp (i : Fin n) : HasCompactSupport (P i) := kψ.fderiv_apply ℝ _
    have mq (i : Fin n) : MemLp (Q i) q μ := by
      have sq : ContDiff ℝ ∞ (Q i) :=
        ((sp i).fderiv_right (by simp)).clm_apply contDiff_const
      exact sq.continuous.memLp_of_hasCompactSupport ((kp i).fderiv_apply ℝ _)
    have ih (i : Fin n) : Integrable (fun y => H s i i y * ψ y) μ :=
      (Lp.memLp _).integrable_mul mψ
    have eq : (∫ y in Ω, u s y * L ψ y) = ∫ y in Ω, ∑ i, H s i i y * ψ y := by
      calc
        _ = ∫ y in Ω, ∑ i, U s y * Q i y := by
          apply integral_congr_ae
          filter_upwards [(hr s hs).ae_eq] with y hy
          rw [hy,← Finset.mul_sum]
        _ = _ := by
          rw [integral_finsetSum (f := fun i y => U s y * Q i y) _ (fun i _ => (Lp.memLp (U s)).integrable_mul (mq i)),
            integral_finsetSum _ (fun i _ => ih i)]
          apply Finset.sum_congr rfl
          intro i _
          exact ((hw s hs).first i (P i) (sp i) (kp i)
            ((tsupport_fderiv_apply_subset ℝ _).trans inψ)).trans
            ((congrArg Neg.neg ((hw s hs).second i i ψ sψ kψ inψ)).trans (neg_neg _))
    rw [j,eq,← integral_const_mul,← integral_add (integrable_finsetSum _ (fun i _ => ih i))
      ((sψ.continuous.integrable_of_hasCompactSupport kψ).const_mul B)]
    refine integral_mono_ae ?_ ((Lp.memLp V).integrable_mul mψ) ?_
    · exact (integrable_finsetSum _ (fun i _ => ih i)).add
        ((sψ.continuous.integrable_of_hasCompactSupport kψ).const_mul B)
    filter_upwards [he s hs] with y hy
    rw [← Finset.sum_mul,← add_mul]
    by_cases hz : ψ y = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ (posψ y)
    have hby := lb y (subset_tsupport ψ hz)
    change _ ≤ (derivWithin U (Icc 0 T) s) y
    linarith
  have green (a ψ : Eucl n → ℝ) (sa : ContDiff ℝ ∞ a) (sp : ContDiff ℝ ∞ ψ)
      (kp : HasCompactSupport ψ) (ip : tsupport ψ ⊆ Ω) :
      (∫ y in Ω, a y * L ψ y) = ∫ y in Ω, L a y * ψ y := by
    let P := fun (b : Eucl n → ℝ) (i : Fin n) => fun y => fderiv ℝ b y (basisVec i)
    have dp (b : Eucl n → ℝ) (hb : ContDiff ℝ ∞ b) (i : Fin n) :
        ContDiff ℝ ∞ (P b i) := (hb.fderiv_right (by simp)).clm_apply contDiff_const
    have cp (b : Eucl n → ℝ) (kb : HasCompactSupport b) (i : Fin n) :
        HasCompactSupport (P b i) := kb.fderiv_apply ℝ _
    have int (b d : Eucl n → ℝ) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d)
        (kd : HasCompactSupport d) :
        Integrable (fun y => b y * d y) (volume.restrict Ω) :=
      (hb.continuous.mul hd.continuous).integrable_of_hasCompactSupport kd.mul_left
    have parts (b d : Eucl n → ℝ) (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d)
        (kd : HasCompactSupport d) (id' : tsupport d ⊆ Ω) (i : Fin n) :
        (∫ y in Ω, b y * P d i y) = -∫ y in Ω, P b i y * d y := by
      have e1 (y) (hy : y ∉ Ω) : b y * P d i y = 0 := by
        have h : y ∉ tsupport (P d i) := fun h =>
          hy (id' (tsupport_fderiv_apply_subset ℝ _ h))
        rw [image_eq_zero_of_notMem_tsupport h,mul_zero]
      have e2 (y) (hy : y ∉ Ω) : P b i y * d y = 0 := by
        rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport d from fun h => hy (id' h)),mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero e1,
        setIntegral_eq_integral_of_forall_compl_eq_zero e2]
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (((dp b hb i).continuous.mul hd.continuous).integrable_of_hasCompactSupport kd.mul_left)
        ((hb.continuous.mul (dp d hd i).continuous).integrable_of_hasCompactSupport (cp d kd i).mul_left)
        ((hb.continuous.mul hd.continuous).integrable_of_hasCompactSupport kd.mul_left)
        (fun y _ => hb.differentiable (by simp) y) (fun y _ => hd.differentiable (by simp) y)
    unfold L
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => int a _ sa (dp _ (dp ψ sp i) i) (cp _ (cp ψ kp i) i)),
      integral_finsetSum _ (fun i _ => int _ ψ (dp _ (dp a sa i) i) sp kp)]
    apply Finset.sum_congr rfl
    intro i _
    exact (parts a _ sa (dp ψ sp i) (cp ψ kp i)
      ((tsupport_fderiv_apply_subset ℝ _).trans ip) i).trans
      ((congrArg Neg.neg (parts _ ψ (dp a sa i) sp kp ip i)).trans (neg_neg _))
  intro g sg z zi e ep hm
  by_contra! contra
  let B := (c z.2 * f z - e * (L g z.2 + 2 * (z.1-t))) / 2
  have B1 : B < c z.2 * f z := by unfold B; linarith
  have B2 : 0 < B + e * (L g z.2 + 2 * (z.1-t)) := by unfold B; linarith
  have zc : z ∈ C := ⟨⟨zi.1.1.le,zi.1.2⟩,subset_closure zi.2⟩
  have cf : ContinuousOn f C := cu.mono fun q h => ⟨⟨h.1.1,h.1.2.trans ht.2⟩,h.2⟩
  have low : ∀ᶠ w in 𝓝[C] z, B < c w.2 * f w :=
    ((((hc.comp continuous_snd.continuousOn (show MapsTo Prod.snd C (closure Ω) from fun _ h => h.2))
      z zc).mul (cf z zc)).tendsto.eventually (lt_mem_nhds B1))
  have lc : Continuous (L g) := by
    apply continuous_finsetSum
    intro i _
    have d : ContDiff ℝ ∞ (fun w => fderiv ℝ g w (basisVec i)) :=
      (sg.fderiv_right (by simp)).clm_apply contDiff_const
    exact (d.continuous_fderiv (by simp)).clm_apply continuous_const
  let δ := (B + e * (L g z.2 + 2 * (z.1-t))) / 2
  have dp : 0 < δ := half_pos B2
  have high : ∀ᶠ w : ℝ × Eucl n in 𝓝 z, δ < B + e * (L g w.2 + 2 * (w.1-t)) :=
    (show Continuous (fun w : ℝ × Eucl n => B + e * (L g w.2 + 2 * (w.1-t))) by
      fun_prop).continuousAt.eventually (lt_mem_nhds (half_lt_self B2))
  have ih : ∀ᶠ w in 𝓝 z, 0 < w.1 ∧ w.2 ∈ Ω :=
    (continuous_fst.continuousAt.eventually (lt_mem_nhds zi.1.1)).and
      (continuous_snd.continuousAt.eventually (ho.eventually_mem zi.2))
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp
    (ih.and (high.and ((eventually_nhdsWithin_iff.mp low).and (eventually_nhdsWithin_iff.mp hm))))
  let W := fun w : ℝ × Eucl n => f w - e * (g w.2 - (w.1-t)^2)
  apply heat n Ω t z W r δ ho zi rp dp
  · have := sg.continuous
    exact cf.sub (show Continuous (fun w : ℝ × Eucl n => e * (g w.2 - (w.1-t)^2)) by
      fun_prop).continuousOn
  · exact fun _ h => (sub h).1
  · intro w h le
    have wh := (sub h).1
    have mm := (sub h).2.2.2 ⟨⟨wh.1.le,le⟩,subset_closure wh.2⟩
    unfold W
    linarith
  intro s st ψ sp kp pp one supp
  have ip : tsupport ψ ⊆ Ω := fun y hy => (sub (supp y hy)).1.2
  have lb : ∀ y ∈ tsupport ψ, B ≤ c y * u s y := fun y hy =>
    ((sub (supp y hy)).2.2.1 ⟨st,subset_closure (ip hy)⟩).le
  obtain ⟨d,hd,le⟩ := weak ψ sp kp ip pp s ⟨st.1,st.2.trans ht.2⟩ B lb
  have sc : Continuous (L ψ) := by
    apply continuous_finsetSum
    intro i _
    have d : ContDiff ℝ ∞ (fun w => fderiv ℝ ψ w (basisVec i)) :=
      (sp.fderiv_right (by simp)).clm_apply contDiff_const
    exact (d.continuous_fderiv (by simp)).clm_apply continuous_const
  have kc : HasCompactSupport (L ψ) := by
    apply kp.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra h
    apply hy
    apply Finset.sum_eq_zero
    intro i _
    apply image_eq_zero_of_notMem_tsupport (f := fun z =>
      fderiv ℝ (fun w => fderiv ℝ ψ w (basisVec i)) z (basisVec i))
    exact fun h' => h (tsupport_fderiv_apply_subset ℝ _ (tsupport_fderiv_apply_subset ℝ _ h'))
  have intW (a : ℝ) (ha : a ∈ Icc 0 t) (b : Eucl n → ℝ) (cb : Continuous b)
      (kb : HasCompactSupport b) :
      (∫ y in Ω, W (a,y) * b y) = (∫ y in Ω, u a y * b y) -
        e * ((∫ y in Ω, g y * b y) - (a-t)^2 * ∫ y in Ω, b y) := by
    have iu : Integrable (fun y => u a y * b y) (volume.restrict Ω) := by
      let q := (1 - p⁻¹)⁻¹
      have pq : p.HolderConjugate q := by
        rw [ENNReal.holderConjugate_iff]
        unfold q
        rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr inst.out)]
      have mb : MemLp b q (volume.restrict Ω) := cb.memLp_of_hasCompactSupport kb
      apply ((Lp.memLp (U a)).integrable_mul mb).congr
      filter_upwards [(hr a ⟨ha.1,ha.2.trans ht.2⟩).ae_eq] with y hy
      exact congrArg (· * b y) hy
    have ig : Integrable (fun y => g y * b y) (volume.restrict Ω) :=
      (sg.continuous.mul cb).integrable_of_hasCompactSupport kb.mul_left
    have ib : Integrable b (volume.restrict Ω) := cb.integrable_of_hasCompactSupport kb
    erw [← integral_const_mul, ← integral_sub ig (ib.const_mul _), ← integral_const_mul,
      ← integral_sub iu ((ig.sub (ib.const_mul _)).const_mul _)]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [W,f]
    ring
  refine ⟨d - e * (0 - 2*(s-t)), ?_, ?_⟩
  · have ht2 : HasDerivAt (fun a : ℝ => (a-t)^2) (2*(s-t)) s := by
      simpa [Pi.pow_def] using (((hasDerivAt_id' s).sub_const t).pow 2)
    have h := (hd.mono (Icc_subset_Icc_right ht.2)).sub
      (((hasDerivAt_const s (∫ y in Ω, g y * ψ y)).sub ht2).const_mul e).hasDerivWithinAt
    apply h.congr
    · intro a ha
      simpa only [one,mul_one,Pi.sub_apply] using intW a ha ψ sp.continuous kp
    · simpa only [one,mul_one,Pi.sub_apply] using intW s st ψ sp.continuous kp
  · have iz : (∫ y in Ω, L ψ y) = 0 := by
      have h := green (fun _ => 1) ψ contDiff_const sp kp ip
      have lz : L (fun _ => 1) = fun _ => 0 := by
        funext y
        simp [L]
      simpa only [lz,zero_mul,one_mul,integral_zero] using h
    have bound : (δ - B - e * (2*(s-t))) * (∫ y in Ω, ψ y) ≤
        e * ∫ y in Ω, L g y * ψ y := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_mono_ae ((sp.continuous.integrable_of_hasCompactSupport kp).const_mul _)
        (((lc.mul sp.continuous).integrable_of_hasCompactSupport kp.mul_left).const_mul _) ?_
      filter_upwards with y
      by_cases hz : ψ y = 0
      · simp [hz]
      rw [← mul_assoc e (L g y)]
      apply mul_le_mul_of_nonneg_right _ (pp y)
      have hh := (sub (supp y (subset_tsupport ψ hz))).2.1
      dsimp only at hh
      linarith
    change (∫ y in Ω, W (s,y) * L ψ y) + δ ≤ _
    rw [intW s st _ sc kc,iz,green g ψ sg sp kp ip]
    rw [one,mul_one] at le bound
    linarith

-- It suffices to find a spatial test function at a minimum of the tilted
-- spatial average as a function of time. The missing step is the simultaneous Laplacian bound.
theorem OMA.partial_2
    (contactPrinciple : ∀ (n : ℕ) (Ω : Set (Eucl n)) (t : ℝ) (z : ℝ × Eucl n)
      (W : ℝ × Eucl n → ℝ) (r δ : ℝ),
      IsOpen Ω → z ∈ Ioc 0 t ×ˢ Ω → 0 < r → 0 < δ →
      ContinuousOn W (Icc 0 t ×ˢ closure Ω) →
      (∀ w ∈ Metric.ball z r, 0 < w.1 ∧ w.2 ∈ Ω) →
      (∀ w ∈ Metric.ball z r, w.1 ≤ t → W z ≤ W w) →
      ∃ s ∈ Ioc 0 t, ∃ ψ : Eucl n → ℝ, ContDiff ℝ ∞ ψ ∧
      HasCompactSupport ψ ∧ (∀ y, 0 ≤ ψ y) ∧ (∫ y in Ω, ψ y) = 1 ∧
      (∀ y ∈ tsupport ψ, (s,y) ∈ Metric.ball z r) ∧
      IsLocalMinOn (fun a => (∫ y in Ω, W (a,y) * ψ y) - δ/4 * a) (Icc 0 t) s ∧
      -(δ/2) ≤ ∫ y in Ω, W (s,y) * (∑ i : Fin n,
            fderiv ℝ (fun w => fderiv ℝ ψ w (basisVec i)) y (basisVec i))) :
    ∀ (n : ℕ) (Ω : Set (Eucl n)) (t : ℝ) (z : ℝ × Eucl n)
      (W : ℝ × Eucl n → ℝ) (r δ : ℝ),
      IsOpen Ω → z ∈ Ioc 0 t ×ˢ Ω → 0 < r → 0 < δ →
      ContinuousOn W (Icc 0 t ×ˢ closure Ω) →
      (∀ w ∈ Metric.ball z r, 0 < w.1 ∧ w.2 ∈ Ω) →
      (∀ w ∈ Metric.ball z r, w.1 ≤ t → W z ≤ W w) →
      (∀ (s : ℝ), s ∈ Icc 0 t → ∀ ψ : Eucl n → ℝ, ContDiff ℝ ∞ ψ →
        HasCompactSupport ψ → (∀ y, 0 ≤ ψ y) → (∫ y in Ω, ψ y) = 1 →
        (∀ y ∈ tsupport ψ, (s,y) ∈ Metric.ball z r) →
        ∃ d : ℝ, HasDerivWithinAt (fun a => ∫ y in Ω, W (a,y) * ψ y) d (Icc 0 t) s ∧
          (∫ y in Ω, W (s,y) * (∑ i : Fin n,
            fderiv ℝ (fun w => fderiv ℝ ψ w (basisVec i)) y (basisVec i))) + δ ≤ d) →
      False := by
  intro n Ω t z W r δ ho zi rp dp cw sub mn weak
  have contact := contactPrinciple n Ω t z W r δ ho zi rp dp cw sub mn
  obtain ⟨s,st,ψ,sp,kp,pp,one,supp,hm,hl⟩ := contact
  obtain ⟨d,hd,le⟩ := weak s ⟨st.1.le,st.2⟩ ψ sp kp pp one supp
  have dpos : 0 < d - δ/4 := by linarith
  have der := hd.sub (((hasDerivAt_id' s).const_mul (δ/4)).hasDerivWithinAt)
  have h := hm.hasFDerivWithinAt_nonneg der.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset
      (show segment ℝ s 0 ⊆ Icc 0 t by
        rw [segment_symm,segment_eq_Icc st.1.le]
        exact Icc_subset_Icc_right st.2))
  simp at h
  nlinarith [st.1]

