import OMAStatements.S_mo_428984
import Mathlib

-- Problem: mo-428984
-- Upstream: https://mathoverflow.net/questions/428984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Filter MeasureTheory Set
open scoped InnerProductSpace Topology
open OMA.S_mo_428984

namespace OMA.Aux_mo_428984

lemma compareExp {f g : ℝ → ℝ} {a b T t : ℝ}
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x > 0, HasDerivAt f (g x - a * f x) x)
    (hT : 0 ≤ T) (ht : T ≤ t) (hg : ∀ x ≥ T, g x ≤ a * b) :
    Real.exp (a*t) * (f t - b) ≤ Real.exp (a*T) * (f T - b) := by
  have hm : AntitoneOn (fun x => Real.exp (a*x) * (f x - b)) (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x =>
      Real.exp (a*x) * (g x - a*b)) (convex_Ici T)
      (ContinuousOn.mul (by fun_prop) ((hc.mono (Ici_subset_Ici.mpr hT)).sub continuousOn_const)) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      have h := (((hasDerivAt_id' x).const_mul a).exp).fun_mul
        ((hd x (lt_of_le_of_lt hT hx)).sub_const b)
      convert h.hasDerivWithinAt using 1 <;> try rfl
      ring
    · intro x hx
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hg x (interior_subset hx)))
  exact hm (mem_Ici.mpr le_rfl) ht ht

lemma negD {f g : ℝ → ℝ} {a : ℝ}
    (hd : ∀ x > 0, HasDerivAt f (g x - a * f x) x) :
    ∀ x > 0, HasDerivAt (fun y => -f y) (-g x - a * -f x) x := by
  intro x hx
  convert (hd x hx).neg using 1 <;> try rfl
  ring

lemma exactExp {f : ℝ → ℝ} {a b t : ℝ}
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x > 0, HasDerivAt f (a*b - a * f x) x) (ht : 0 ≤ t) :
    f t - b = Real.exp (-a*t) * (f 0 - b) := by
  have h := compareExp (g := fun _ => a*b) hc hd le_rfl ht (b := b) (fun _ _ => le_rfl)
  have k := compareExp hc.neg (negD (g := fun _ => a*b) hd) le_rfl ht
    (b := -b) (fun _ _ => by simp)
  simp only [mul_zero, Real.exp_zero, one_mul, Pi.neg_apply, neg_sub_neg] at h k
  rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul, eq_div_iff (Real.exp_pos _).ne']
  linarith

lemma upper {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x > 0, HasDerivAt f (g x - a * f x) x)
    (hg : Tendsto g atTop (𝓝 (a*b))) (d : ℝ) (hd' : b < d) :
    ∀ᶠ t in atTop, f t < d := by
  obtain ⟨c, hbc, hcd⟩ := exists_between hd'
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0 : ℝ)).and (hg.eventually (gt_mem_nhds (mul_lt_mul_of_pos_left hbc ha))))
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop ha)).mul_const (Real.exp (a*T) * (f T - c))
  rw [zero_mul] at he
  filter_upwards [eventually_ge_atTop T, he.eventually (gt_mem_nhds (sub_pos.mpr hcd))] with t ht he'
  have h := compareExp hc hd (hT T le_rfl).1 ht (b := c) (fun x hx => (hT x hx).2.le)
  change Real.exp (-(a*t)) * _ < d - c at he'
  rw [Real.exp_neg, ← div_eq_inv_mul] at he'
  have hh := (le_div_iff₀ (Real.exp_pos (a*t))).mpr (by rw [mul_comm]; exact h :
    (f t - c) * Real.exp (a*t) ≤ Real.exp (a*T) * (f T - c))
  linarith

lemma converge {f g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hc : ContinuousOn f (Ici 0))
    (hd : ∀ x > 0, HasDerivAt f (g x - a * f x) x)
    (hg : Tendsto g atTop (𝓝 (a*b))) : Tendsto f atTop (𝓝 b) := by
  refine tendsto_order.mpr ⟨?_, upper ha hc hd hg⟩
  intro d hd'
  have hn := hg.neg
  rw [← mul_neg] at hn
  simpa using upper ha hc.neg (negD hd) hn (-d) (neg_lt_neg hd')

variable {μ : ℝ → Measure Sphere} (heat : HeatFlow μ)
include heat

lemma cm (n : ℕ) (v : E) : ContinuousOn (fun t => moment (μ t) n v) (Ici 0) :=
  heat.continuous (fun x => ⟪v, (x : E)⟫_ℝ ^ n) (by fun_prop)

lemma mass (t : ℝ) (ht : 0 ≤ t) (v : E) :
    moment (μ t) 0 v = (μ 0).real univ := by
  have h := exactExp (a := 0) (b := 0) (cm heat 0 v)
    (fun x hx => by simpa using heat.equation 0 v x hx) ht
  simp only [sub_zero, neg_zero, zero_mul, Real.exp_zero, one_mul] at h
  rw [h]
  simp [moment]

lemma first (hi : MinkowskiConditions (μ 0)) (t : ℝ) (ht : 0 ≤ t) (v : E) :
    moment (μ t) 1 v = 0 := by
  have h := exactExp (a := 2) (b := 0) (cm heat 1 v)
    (fun x hx => by have h := heat.equation 1 v x hx; norm_num at h ⊢; exact h) ht
  simpa [hi.1 v] using h

lemma second (t : ℝ) (ht : 0 ≤ t) (v : E) :
    moment (μ t) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3 =
      Real.exp (-6 * t) * (moment (μ 0) 2 v - ‖v‖ ^ 2 * (μ 0).real univ / 3) := by
  apply exactExp (a := 6) (cm heat 2 v) _ ht
  intro x hx
  have h := heat.equation 2 v x hx
  norm_num [mass heat x hx.le v] at h
  convert h using 1
  ring

lemma limits (hi : MinkowskiConditions (μ 0)) (v : E) (n : ℕ) :
    Tendsto (fun t => moment (μ t) n v) atTop (𝓝 (roundMoment ((μ 0).real univ) v n)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [roundMoment]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => (mass heat t ht v).symm)
  | one =>
    rw [roundMoment]
    exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht => (first heat hi t ht v).symm)
  | more n ih _ =>
    let a : ℝ := ((n : ℝ)+2) * (n+3)
    let c : ℝ := ((n : ℝ)+2) * (n+1) * ‖v‖^2
    refine converge (g := fun t => c * moment (μ t) n v) (a := a)
      (by unfold a; positivity) (cm heat _ v) ?_ ?_
    · intro x hx
      have h := heat.equation (n+2) v x hx
      rw [Nat.add_sub_cancel] at h
      convert h using 1
      unfold a c
      push_cast
      ring
    · rw [roundMoment, show a * (((n : ℝ)+1) * ‖v‖^2 / (n+3) * roundMoment ((μ 0).real univ) v n) =
          c * roundMoment ((μ 0).real univ) v n by
            unfold a c
            field_simp]
      exact ih.const_mul c

omit heat in
lemma positive_iff (ν : Measure Sphere) [IsFiniteMeasure ν] (v : E) :
    0 < moment ν 2 v ↔ 0 < ν {x | ⟪v, (x : E)⟫_ℝ ≠ 0} := by
  let f : Sphere → ℝ := fun x => ⟪v, (x : E)⟫_ℝ ^ 2
  have hc : Continuous f := by unfold f; fun_prop
  have hf : 0 ≤ f := fun x => sq_nonneg _
  have hs : Function.support f = {x : Sphere | ⟪v, (x : E)⟫_ℝ ≠ 0} := by
    ext x
    simp [Function.support, f]
  rw [← hs]
  exact integral_pos_iff_support_of_nonneg hf
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma conditions (hi : MinkowskiConditions (μ 0)) (t : ℝ) (ht : 0 ≤ t) :
    MinkowskiConditions (μ t) := by
  refine ⟨first heat hi t ht, ?_⟩
  intro v hv
  let := heat.finite 0 le_rfl
  let := heat.finite t ht
  apply (positive_iff _ _).mp
  have hp := (positive_iff _ _).mpr (hi.2 v hv)
  have he : Real.exp (-6*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hn := measureReal_nonneg (μ := μ 0) (s := univ)
  have hq : 0 ≤ (1 - Real.exp (-6*t)) * (‖v‖^2 * (μ 0).real univ / 3) :=
    mul_nonneg (sub_nonneg.mpr he) (by positivity)
  linarith only [second heat t ht v, hq, mul_pos (Real.exp_pos (-6*t)) hp]

end OMA.Aux_mo_428984
open OMA.Aux_mo_428984

theorem OMA.solution : type_of% @OMA.S_mo_428984.main := by
  intro mink μ heat K₀ initial
  have hi := (mink.characterization _ (heat.finite 0 le_rfl)).mp ⟨K₀, initial⟩
  have ex : ∀ t : ℝ, ∃ K : ConvexBody E, (t = 0 → K = K₀) ∧ (0 ≤ t → Realizes K (μ t)) := by
    intro t
    by_cases hz : t = 0
    · subst t
      exact ⟨K₀, fun _ => rfl, fun _ => initial⟩
    by_cases ht : 0 ≤ t
    · obtain ⟨K, hK⟩ := (mink.characterization _ (heat.finite t ht)).mpr (conditions heat hi t ht)
      exact ⟨K, fun h => (hz h).elim, fun _ => hK⟩
    exact ⟨K₀, fun _ => rfl, fun h => (ht h).elim⟩
  choose K hk using ex
  have hr : ∀ t ≥ 0, Realizes (K t) (μ t) := fun t => (hk t).2
  refine ⟨K, (hk 0).1 rfl, hr, ?_, ?_, ?_, ?_, second heat, fun n v => limits heat hi v n⟩
  · intro t ht
    obtain ⟨h, _, _, hh⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      (K t).convex (hr t ht).1 (K t).isCompact.isBounded
    refine ⟨h.symm ∘ (Subtype.val : Sphere → E),
      h.symm.isEmbedding.comp Topology.IsEmbedding.subtypeVal, ?_⟩
    rw [Set.range_comp, Subtype.range_val]
    change h.symm '' Metric.sphere (0 : E) 1 = _
    rw [← hh, Set.image_image]
    simp
  · intro t ht L hl
    exact mink.uniqueness _ _ _ (heat.finite t ht) (hr t ht) hl
  · intro f hf N hN
    apply (heat.continuous f hf).congr
    intro t ht
    obtain ⟨hm, he⟩ := hN t ht
    exact (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm.trans (by rw [he])
  · intro t ht
    exact (ENNReal.toReal_eq_toReal_iff' (heat.finite t ht).measure_univ_lt_top.ne
      (heat.finite 0 le_rfl).measure_univ_lt_top.ne).mp (by
        simpa [moment, Measure.real] using mass heat t ht 0)
