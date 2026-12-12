import OMAStatements.S_mo_248436
import Mathlib

-- Problem: mo-248436
-- Upstream: https://mathoverflow.net/questions/248436
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Filter
namespace OMA.Aux_mo_248436

lemma profile (a : ℝ) (ha : 1 < a) :
    ∃ u v f : ℝ → ℝ, (∀ x, HasDerivAt u (v x) x) ∧ Continuous v ∧
      Tendsto u atTop (nhds 0) ∧ Tendsto u atBot (nhds 0) ∧
      Integrable (fun x => u x ^ 2) ∧ 0 < ∫ x, u x ^ 2 ∧
      Continuous f ∧ (∀ x, v x + f x * u x = 0) ∧
      (∀ x, a * f x ^ 2 ≤ 1) := by
  have ha0 : 0 < a := by linarith
  let u := fun x : ℝ => (a + x ^ 2)⁻¹
  let f := fun x : ℝ => 2 * x / (a + x ^ 2)
  have hu : Continuous u := by unfold u; fun_prop (disch := intro x; positivity)
  have hf : Continuous f := by unfold f; fun_prop (disch := intro x; positivity)
  have hi : Integrable (fun x => u x ^ 2) := by
    refine integrable_inv_one_add_sq.mono' (hu.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    unfold u
    rw [inv_pow]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_nonneg (a + x ^ 2 - 1)]
  have ht : Tendsto u atTop (nhds 0) := by
    apply Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_mono (fun x => le_add_of_nonneg_left ha0.le)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  refine ⟨u, fun x => -(f x * u x), f, ?_, (hf.mul hu).neg, ht, ?_, hi, ?_, hf,
    fun x => neg_add_cancel _, ?_⟩
  · intro x
    have h := (((hasDerivAt_id' x).pow 2).const_add a).inv (by dsimp; positivity)
    apply h.congr_deriv
    simp [f, u, div_eq_mul_inv, ← inv_pow]
    ring
  · simpa [Function.comp_def, u] using ht.comp tendsto_neg_atBot_atTop
  · rw [integral_pos_iff_support_of_nonneg (fun x => sq_nonneg _) hi]
    have hs : Function.support (fun x => u x ^ 2) = Set.univ := by
      ext x
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      unfold u
      positivity
    rw [hs]
    simp
  · intro x
    unfold f
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (a - x ^ 2)]

end OMA.Aux_mo_248436

theorem OMA.solution : type_of% @OMA.S_mo_248436.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c f u v hc _ hb hs hd hv ht hbot hi hg
    obtain ⟨M, hM⟩ := hb
    have hu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    have hj : Integrable (fun x => 2 * u x * v x) := by
      refine (hg.add (hi.const_mul (1 + 2 * M))).mono'
        (by exact (show Continuous (fun x => 2 * u x * v x) by fun_prop).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_le]
      obtain ⟨hl, hr⟩ := abs_le.mp (hM x)
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (u x)),
          sq_nonneg (v x + f x * u x + u x)]
      · nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (u x)),
          sq_nonneg (v x + f x * u x - u x)]
    have hz : (∫ x, 2 * u x * v x) = 0 := by
      have h := integral_of_hasDerivAt_of_tendsto
        (f := fun x => u x ^ 2) (fun x => by simpa [Pi.pow_def] using (hd x).pow 2)
        hj (hbot.pow 2) (ht.pow 2)
      simpa using h
    obtain ⟨d, he, hf⟩ : ∃ d : ℝ, d ^ 2 = c ^ 2 ∧ ∀ x, c ^ 2 ≤ d * f x := by
      rcases hs with h | h
      · exact ⟨c, rfl, fun x => by nlinarith [h x]⟩
      · exact ⟨-c, by ring, fun x => by nlinarith [h x]⟩
    have h := integral_mono ((hi.const_mul (c ^ 2)).add (hj.const_mul d)) hg
      (by
        intro x
        simp only [Pi.add_apply]
        nlinarith only [sq_nonneg (v x + f x * u x - d * u x),
          mul_le_mul_of_nonneg_right (hf x) (sq_nonneg (u x)),
          congrArg (fun t => t * u x ^ 2) he])
    simp only [Pi.add_apply] at h
    rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul,
      integral_const_mul, hz, mul_zero, add_zero] at h
    exact h
  · intro f g u v hf hg hd he a b
    let F := fun x => ∫ t in (0 : ℝ)..x, f t
    have hF : ∀ x, HasDerivAt F (f x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
        hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    have hC : Continuous F := continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt
    have hD : ∀ x, HasDerivAt (fun t => Real.exp (F t) * u t) (Real.exp (F x) * g x) x := by
      intro x
      rw [← he, show Real.exp (F x) * (v x + f x * u x) =
        Real.exp (F x) * f x * u x + Real.exp (F x) * v x by ring]
      exact (hF x).exp.mul (hd x)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun x _ => hD x) ((hC.rexp.mul hg).intervalIntegrable _ _)
    change u b = Real.exp (-F b) * (Real.exp (F a) * u a + ∫ t in a..b, Real.exp (F t) * g t)
    rw [h, add_sub_cancel, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · intro C
    let a := |C| + 2
    have ha : 1 < a := by unfold a; linarith [abs_nonneg C]
    obtain ⟨u,v,f,hd,hv,ht,hb,hi,hp,_,he,hf⟩ := OMA.Aux_mo_248436.profile a ha
    have hl (x : ℝ) : a * v x ^ 2 ≤ u x ^ 2 := by
      rw [show v x = -(f x * u x) by linarith [he x], neg_sq, mul_pow, ← mul_assoc]
      simpa using mul_le_mul_of_nonneg_right (hf x) (sq_nonneg (u x))
    have hj : Integrable (fun x => v x ^ 2) := by
      refine hi.mono' (hv.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [hl x, sq_nonneg (v x)]
    refine ⟨u,v,hd,hv,ht,hb,hi,hj,?_⟩
    have h := integral_mono (hj.const_mul a) hi hl
    rw [integral_const_mul] at h
    have hn : 0 ≤ ∫ x, v x ^ 2 := integral_nonneg fun x => sq_nonneg _
    rcases hn.eq_or_lt with hz | hz
    · rwa [← hz, mul_zero]
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by unfold a; linarith [le_abs_self C]) hz) h
  · obtain ⟨u,v,f,hd,hv,ht,hb,hi,hp,hc,he,hf⟩ :=
      OMA.Aux_mo_248436.profile 2 (by norm_num)
    exact ⟨f,u,v,hc,fun x => by nlinarith [hf x, sq_abs (f x)],hd,hv,ht,hb,hi,hp,he⟩
  · intro c u hc hi
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hi
      (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg x]) (sq_nonneg _)
  · intro C
    let a := |C| + 2
    have ha : 1 < a := by unfold a; linarith [abs_nonneg C]
    have ha0 : 0 < a := by linarith
    let r := a⁻¹
    have hr : 0 < r := by unfold r; positivity
    let u : ℝ → ℂ := fun x => ↑(max (r - |x|) 0)
    have hu : Continuous u := by unfold u; fun_prop
    let p := fun x => ‖u x‖ ^ 2
    let q := fun x : ℝ => ‖(↑|x| : ℂ) * u x‖ ^ 2
    have hz (x : ℝ) (hx : r ≤ |x|) : u x = 0 := by
      simp [u, max_eq_right (sub_nonpos.mpr hx)]
    have hp : Continuous p := by unfold p; fun_prop
    have hq : Continuous q := by unfold q; fun_prop
    have sp : HasCompactSupport p := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r))
      intro x hx
      apply abs_le.mp
      by_contra! h
      exact hx (by simp [p, hz x h.le])
    have sq : HasCompactSupport q := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r))
      intro x hx
      apply abs_le.mp
      by_contra! h
      exact hx (by simp [q, hz x h.le])
    have hi := hp.integrable_of_hasCompactSupport sp (μ := volume)
    have hj := hq.integrable_of_hasCompactSupport sq (μ := volume)
    have hpos : 0 < ∫ x, p x := hp.integral_pos_of_hasCompactSupport_nonneg_nonzero sp
      (fun x => sq_nonneg _) (x := 0) (by simp [p,u,max_eq_left hr.le,hr.ne'])
    refine ⟨u,hu,hi,hj,?_⟩
    have h : (fun x => a * q x) ≤ p := by
      intro x
      rcases le_total r |x| with hx | hx
      · simp [p,q,hz x hx]
      have h1 : a * |x| ≤ 1 := by
        rw [mul_comm, ← le_div_iff₀ ha0, one_div]
        exact hx
      have h2 : |x| ≤ 1 := by nlinarith [abs_nonneg x]
      unfold p q
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, mul_pow, ← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg x)])
    have hm := integral_mono (hj.const_mul a) hi h
    rw [integral_const_mul] at hm
    change C * (∫ x, q x) < ∫ x, p x
    have hn : 0 ≤ ∫ x, q x := integral_nonneg fun x => sq_nonneg _
    rcases hn.eq_or_lt with he | he
    · rwa [← he, mul_zero]
    · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by unfold a; linarith [le_abs_self C]) he) hm
