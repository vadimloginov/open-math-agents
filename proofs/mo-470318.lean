import OMAStatements.S_mo_470318
import Mathlib

-- Problem: mo-470318
-- Upstream: https://mathoverflow.net/questions/470318
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux470318

open Filter Topology MeasureTheory

lemma hasDerivAt_I (σ ε x : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun z : ℝ => ∫ y in (-ε)..ε, Real.exp (-(y - z) ^ 2 / (2 * σ)))
      (∫ y in (-ε)..ε, Real.exp (-(y - x) ^ 2 / (2 * σ)) * ((y - x) / σ)) x := by
  have hcont : ∀ z : ℝ, Continuous (fun y : ℝ => Real.exp (-(y - z) ^ 2 / (2 * σ))) := by
    intro z; fun_prop
  have hcont' : Continuous (fun y : ℝ => Real.exp (-(y - x) ^ 2 / (2 * σ)) * ((y - x) / σ)) := by
    fun_prop
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => Real.exp (-(y - z) ^ 2 / (2 * σ)))
    (F' := fun z y => Real.exp (-(y - z) ^ 2 / (2 * σ)) * ((y - z) / σ))
    (bound := fun _ => (|ε| + |x| + 1) / σ)
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z => (hcont z).aestronglyMeasurable)
    ((hcont x).intervalIntegrable _ _) hcont'.aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable _ _) ?_).2
  · refine Eventually.of_forall fun y hy z hz => ?_
    rw [Set.uIoc, Set.mem_Ioc] at hy
    rw [Metric.mem_ball, Real.dist_eq] at hz
    have hy' : |y| ≤ |ε| := by
      have h1 := hy.1
      have h2 := hy.2
      have h3 := min_le_left (-ε) ε
      have h4 := min_le_right (-ε) ε
      have h5 := le_max_left (-ε) ε
      have h6 := le_max_right (-ε) ε
      have h7 := le_abs_self ε
      have h8 := neg_abs_le ε
      rw [abs_le]
      constructor
      · rcases min_choice (-ε) ε with h | h <;> linarith
      · rcases max_choice (-ε) ε with h | h <;> linarith
    have hyz : |y - z| ≤ |ε| + |x| + 1 := by
      have e : y - z = y - x - (z - x) := by ring
      have a1 := abs_sub (y - x) (z - x)
      have a2 := abs_sub y x
      rw [e]; linarith
    have hexp : Real.exp (-(y - z) ^ 2 / (2 * σ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (y - z) ^ 2 / (2 * σ) := by positivity
      have e : -(y - z) ^ 2 / (2 * σ) = -((y - z) ^ 2 / (2 * σ)) := by ring
      rw [e]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hσ]
    calc Real.exp (-(y - z) ^ 2 / (2 * σ)) * (|y - z| / σ)
        ≤ 1 * ((|ε| + |x| + 1) / σ) := by
          apply mul_le_mul hexp _ (by positivity) zero_le_one
          exact div_le_div_of_nonneg_right hyz hσ.le
      _ = _ := one_mul _
  · refine Eventually.of_forall fun y _ z _ => ?_
    have h1 : HasDerivAt (fun z : ℝ => -(y - z) ^ 2 / (2 * σ)) ((y - z) / σ) z := by
      have := ((((hasDerivAt_id z).const_sub y).pow 2).neg).div_const (2 * σ)
      refine HasDerivAt.congr_deriv this ?_
      simp only [id, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      field_simp
    exact h1.exp

lemma key (σ ε x : ℝ) (hσ : 0 < σ) (hε : 0 < ε) :
    |OMA.S_mo_470318.G ε x (1 - σ) + x / σ| ≤ ε / σ := by
  have hI := hasDerivAt_I σ ε x hσ
  have hcont : ∀ z : ℝ, Continuous (fun y : ℝ => Real.exp (-(y - z) ^ 2 / (2 * σ))) := by
    intro z; fun_prop
  have hcont' : Continuous (fun y : ℝ => Real.exp (-(y - x) ^ 2 / (2 * σ)) * ((y - x) / σ)) := by
    fun_prop
  have hcontZ : Continuous (fun y : ℝ => Real.exp (-y ^ 2 / 2)) := by fun_prop
  have hlt : -ε < ε := by linarith
  have hZ : 0 < ∫ y in (-ε)..ε, Real.exp (-y ^ 2 / 2) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hcontZ.intervalIntegrable _ _)
      (fun y _ => Real.exp_pos _) hlt
  have hIpos : 0 < ∫ y in (-ε)..ε, Real.exp (-(y - x) ^ 2 / (2 * σ)) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((hcont x).intervalIntegrable _ _)
      (fun y _ => Real.exp_pos _) hlt
  have hs : 0 < Real.sqrt σ := Real.sqrt_pos.mpr hσ
  set Z := ∫ y in (-ε)..ε, Real.exp (-y ^ 2 / 2) with hZdef
  set I := ∫ y in (-ε)..ε, Real.exp (-(y - x) ^ 2 / (2 * σ)) with hIdef
  set I' := ∫ y in (-ε)..ε, Real.exp (-(y - x) ^ 2 / (2 * σ)) * ((y - x) / σ) with hI'def
  have hFeq : (fun z => OMA.S_mo_470318.F ε z (1 - σ)) =
      fun z => (1 / Real.sqrt σ * ∫ y in (-ε)..ε, Real.exp (-(y - z) ^ 2 / (2 * σ))) / Z := by
    funext z
    unfold OMA.S_mo_470318.F
    rw [sub_sub_cancel, intervalIntegral.integral_const_mul]
  have hd : deriv (fun z => OMA.S_mo_470318.F ε z (1 - σ)) x = (1 / Real.sqrt σ * I') / Z := by
    rw [hFeq]
    exact ((hI.const_mul (1 / Real.sqrt σ)).div_const Z).deriv
  have hFx : OMA.S_mo_470318.F ε x (1 - σ) = (1 / Real.sqrt σ * I) / Z := congrFun hFeq x
  have hG : OMA.S_mo_470318.G ε x (1 - σ) = I' / I := by
    unfold OMA.S_mo_470318.G
    rw [hd, hFx]
    field_simp
  have hsum : I' + x / σ * I
      = ∫ y in (-ε)..ε, Real.exp (-(y - x) ^ 2 / (2 * σ)) * (y / σ) := by
    rw [hI'def, hIdef, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hcont'.intervalIntegrable _ _)
        (((hcont x).const_mul _).intervalIntegrable _ _)]
    congr 1
    funext y
    ring
  have hcy : Continuous (fun y : ℝ => Real.exp (-(y - x) ^ 2 / (2 * σ)) * (y / σ)) := by
    fun_prop
  have hup : I' + x / σ * I ≤ ε / σ * I := by
    rw [hsum, hIdef, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlt.le (hcy.intervalIntegrable _ _)
      (((hcont x).const_mul _).intervalIntegrable _ _)
    intro y hy
    have : y / σ ≤ ε / σ := div_le_div_of_nonneg_right hy.2 hσ.le
    nlinarith [Real.exp_pos (-(y - x) ^ 2 / (2 * σ))]
  have hlo : -(ε / σ) * I ≤ I' + x / σ * I := by
    rw [hsum, hIdef, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlt.le
      (((hcont x).const_mul _).intervalIntegrable _ _) (hcy.intervalIntegrable _ _)
    intro y hy
    have : -(ε / σ) ≤ y / σ := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right hy.1 hσ.le
    nlinarith [Real.exp_pos (-(y - x) ^ 2 / (2 * σ))]
  have e : OMA.S_mo_470318.G ε x (1 - σ) + x / σ = (I' + x / σ * I) / I := by
    rw [hG]; field_simp
  rw [e, abs_le]
  constructor
  · rw [le_div_iff₀ hIpos]; exact hlo
  · rw [div_le_iff₀ hIpos]; exact hup

end OMA.Aux470318

theorem OMA.solution : type_of% @OMA.S_mo_470318.main := by
  intro T hT
  have h1 : ∀ ε : ℝ, 0 < ε → ∀ x t : ℝ, t ≤ T →
      |OMA.S_mo_470318.G ε x t + x / (1 - t)| ≤ ε / (1 - t) := by
    intro ε hε x t ht
    have := OMA.Aux470318.key (1 - t) ε x (by linarith) hε
    rwa [sub_sub_cancel] at this
  refine ⟨fun ε hε x t _ ht => h1 ε hε x t ht, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hT' : 0 < 1 - T := by linarith
  have hmem : Set.Ioo (0 : ℝ) (δ * (1 - T)) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by positivity)
  filter_upwards [hmem] with ε hε p hp
  have ht : 0 < 1 - p.2 := by linarith [hp.2]
  have hb := h1 ε hε.1 p.1 p.2 hp.2
  rw [dist_comm, Real.dist_eq]
  have e : OMA.S_mo_470318.G ε p.1 p.2 - -p.1 / (1 - p.2)
      = OMA.S_mo_470318.G ε p.1 p.2 + p.1 / (1 - p.2) := by ring
  rw [e]
  refine lt_of_le_of_lt hb ?_
  rw [div_lt_iff₀ ht]
  have : δ * (1 - T) ≤ δ * (1 - p.2) := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    linarith [hp.2]
  linarith [hε.2]
