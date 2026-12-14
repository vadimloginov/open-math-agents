import OMAStatements.S_mo_115689
import Mathlib

-- Problem: mo-115689
-- Upstream: https://mathoverflow.net/questions/115689
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_115689
open OMA.S_mo_115689

lemma radius (h : FiberCoordinate) (q : Tube) :
    ‖planeChart h q‖ = Real.exp (-h.coord q.2) := by
  rw [planeChart, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Circle.norm_coe, mul_one]

lemma mem_chart (h : FiberCoordinate) (z : ℂ) :
    z ∈ Set.range (planeChart h) ↔ 0 < ‖z‖ ∧ -Real.log ‖z‖ ∈ Set.range h.coord := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [radius, Real.log_exp, neg_neg]
    exact ⟨Real.exp_pos _, q.2, rfl⟩
  · rintro ⟨hz, p, hp⟩
    refine ⟨(↑z.arg, p), ?_⟩
    simp only [planeChart, hp, neg_neg, Real.exp_log hz, Real.Angle.toCircle_coe,
      Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

lemma chart_open (h : FiberCoordinate) : IsOpen (Set.range (planeChart h)) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨ha, hb⟩ := (mem_chart h z).mp hz
  have hc : ContinuousAt (fun w : ℂ => -Real.log ‖w‖) z :=
    ((Real.continuousAt_log ha.ne').comp continuous_norm.continuousAt).neg
  filter_upwards [continuous_norm.continuousAt (isOpen_Ioi.mem_nhds ha),
    hc (h.openRange.mem_nhds hb)] with w hw hw'
  exact (mem_chart h w).mpr ⟨hw, hw'⟩

lemma kahler (h : FiberCoordinate) (hd : deriv h.coord 0 = 1) : KahlerCylinder h := by
  refine ⟨?_, chart_open h, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x,p⟩ ⟨y,q⟩ he
    have hn := congrArg norm he
    rw [radius, radius] at hn
    have hp : p = q := h.injective (neg_injective (Real.exp_injective hn))
    subst q
    have hnz : (Real.exp (-h.coord p) : ℂ) ≠ 0 := by exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have he' : (x.toCircle : ℂ) = y.toCircle := mul_left_cancel₀ hnz he
    have hx := congrArg (fun z : ℂ => (z.arg : Real.Angle)) he'
    simpa using hx
  · intro p u
    have hn := (h.deriv_pos p).ne'
    apply Prod.ext <;> simp [OMA.S_mo_115689.rotation] <;> field_simp
  · intro p u v
    unfold symplecticForm OMA.S_mo_115689.rotation metric
    dsimp
    ring
  · rintro p ⟨x,y⟩ hn
    have ha := h.deriv_pos p
    change 0 < x * x / deriv h.coord p + deriv h.coord p * y * y
    rw [mul_assoc (deriv h.coord p)]
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        exact hn (by simp [hx, hy])
      exact add_pos_of_nonneg_of_pos (div_nonneg (mul_self_nonneg _) ha.le)
        (mul_pos ha (mul_self_pos.mpr hy))
    exact add_pos_of_pos_of_nonneg (div_pos (mul_self_pos.mpr hx) ha)
      (mul_nonneg ha.le (mul_self_nonneg _))
  · intro x y
    simp [symplecticForm, metric, hd]

noncomputable def alt : FiberCoordinate where
  coord := Real.exp
  smooth := Real.contDiff_exp
  injective := Real.exp_injective
  openRange := by rw [Real.range_exp]; exact isOpen_Ioi
  deriv_pos p := by rw [Real.deriv_exp]; exact Real.exp_pos _

lemma adapted : IsAdapted standard := by
  intro c v
  have he : (fun z : ℂ => planeChart standard (↑(c + v * z.re), v * z.im)) =
      fun z : ℂ => Complex.exp ((c + v * z) * Complex.I) := by
    funext z
    simp only [planeChart, standard, id_eq, Real.Angle.toCircle_coe, Circle.coe_exp,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp
  rw [he]
  fun_prop

end OMA.Aux_mo_115689

open OMA.S_mo_115689 OMA.Aux_mo_115689

theorem OMA.solution : type_of% @OMA.S_mo_115689.main := by
  let : CompactSpace Base := AddCircle.homeomorphCircle'.symm.compactSpace
  have hc : Continuous zeroSection := continuous_id.prodMk continuous_const
  refine ⟨Topology.IsEmbedding.of_comp hc continuous_fst (Topology.IsEmbedding.id),
    isCompact_range hc, kahler standard (by simp [standard]), adapted,
    alt, kahler alt (by simp [alt, Real.deriv_exp]), ?_⟩
  rintro ⟨f, g, hf, _, hi, _, hd, _⟩
  have he (z : ℂ) : Complex.exp z ∈ Set.range (planeChart standard) :=
    (mem_chart _ _).mpr ⟨norm_pos_iff.mpr (Complex.exp_ne_zero _), _, rfl⟩
  have hdiff : Differentiable ℂ (f ∘ Complex.exp) := fun z =>
    (hd.differentiableAt ((chart_open standard).mem_nhds (he z))).comp z
      (Complex.differentiable_exp z)
  have hb : Bornology.IsBounded (Set.range (f ∘ Complex.exp)) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    obtain ⟨q, hq⟩ := hf (he z)
    rw [Function.comp_apply, ← hq, radius, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (Real.exp_pos _).le
  have heq := hi.injOn (he 0) (he 1) (hdiff.apply_eq_apply_of_bounded hb 0 1)
  have hn := congrArg norm heq
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_injective.eq_iff] at hn
  simp at hn
