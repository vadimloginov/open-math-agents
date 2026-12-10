import OMAStatements.S_mo_119318
import Mathlib

-- Problem: mo-119318
-- Upstream: https://mathoverflow.net/questions/119318
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_119318

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
open OMA.S_mo_119318

lemma density_pos {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (s x : Fin d → ℝ) :
    0 < density v s x :=
  Finset.prod_pos fun k _ => gaussianPDFReal_pos (s k) v (x k) hv

lemma density_int {d : ℕ} (v : ℝ≥0) (s : Fin d → ℝ) :
    Integrable (density v s) := by
  unfold density
  rw [volume_pi]
  exact Integrable.fintype_prod fun k => integrable_gaussianPDFReal (s k) v

lemma density_one {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (s : Fin d → ℝ) :
    ∫ x, density v s x = 1 := by
  unfold density
  rw [integral_fintype_prod_volume_eq_prod]
  simp [integral_gaussianPDFReal_eq_one _ hv]

lemma mixture_int {m d : ℕ} (v : ℝ≥0) (s : Fin m → Fin d → ℝ) :
    Integrable (mixture v s) := by
  unfold mixture
  exact (integrable_finsetSum _ fun j _ => density_int v (s j)).div_const _

lemma mixture_pos {m d : ℕ} [NeZero m] {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin m → Fin d → ℝ) (x : Fin d → ℝ) : 0 < mixture v s x := by
  unfold mixture
  exact div_pos (Finset.sum_pos (fun j _ => density_pos hv _ _) Finset.univ_nonempty)
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m))

lemma mixture_one {m d : ℕ} [NeZero m] {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin m → Fin d → ℝ) : ∫ x, mixture v s x = 1 := by
  unfold mixture
  rw [integral_div, integral_finsetSum _ (fun j _ => density_int v (s j))]
  simp [density_one hv]

lemma density_ratio {d : ℕ} {v : ℝ≥0} (hv : v ≠ 0) (t s x : Fin d → ℝ) :
    density v s x = density v t x * Real.exp (affineScore v t s x) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  unfold density affineScore
  rw [Finset.sum_div, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  simp only [gaussianPDFReal]
  simp only [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

lemma mixture_ratio {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (t : Fin d → ℝ) (s : Fin m → Fin d → ℝ) (x : Fin d → ℝ) :
    mixture v s x = density v t x * score v t s x / m := by
  unfold mixture score
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact density_ratio hv t (s j) x

lemma score_cont {m d : ℕ} (v : ℝ≥0) (t : Fin d → ℝ) (s : Fin m → Fin d → ℝ) :
    Continuous (score v t s) := by
  unfold score affineScore
  fun_prop

lemma score_pos {m d : ℕ} [NeZero m] (v : ℝ≥0) (t : Fin d → ℝ)
    (s : Fin m → Fin d → ℝ) (x : Fin d → ℝ) : 0 < score v t s x := by
  exact Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty

lemma region_meas {m d : ℕ} (v : ℝ≥0) (t : Fin d → ℝ) (s : Fin m → Fin d → ℝ) (c : ℝ) :
    MeasurableSet (region v t s c) :=
  measurableSet_le (score_cont v t s).measurable measurable_const


lemma optimal {m d : ℕ} [NeZero m] {v : ℝ≥0} (hv : v ≠ 0)
    (t : Fin d → ℝ) (s : Fin m → Fin d → ℝ) {c : ℝ}
    (hc : 0 < c) (D : Set (Fin d → ℝ)) (hD : MeasurableSet D) :
    power v t D - power v t (region v t s c) ≤
      (m : ℝ) / c * (errorMass v s D - errorMass v s (region v t s c)) := by
  let K : ℝ := (m : ℝ) / c
  let f : (Fin d → ℝ) → ℝ := fun x => density v t x - K * mixture v s x
  have hfi : Integrable f := (density_int v t).sub ((mixture_int v s).const_mul K)
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hf (x : Fin d → ℝ) :
      f x = density v t x * (c - score v t s x) / c := by
    dsimp [f, K]
    rw [mixture_ratio hv]
    field_simp
  have hp (x : Fin d → ℝ) (hx : x ∈ region v t s c) : 0 ≤ f x := by
    rw [hf]
    exact div_nonneg (mul_nonneg (density_pos hv t x).le (sub_nonneg.mpr hx)) hc.le
  have hn (x : Fin d → ℝ) (hx : x ∉ region v t s c) : f x ≤ 0 := by
    rw [hf]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (density_pos hv t x).le (sub_nonpos.mpr (le_of_not_ge hx))) hc.le
  have hI : ∫ x in D, f x ≤ ∫ x in region v t s c, f x := by
    rw [← integral_indicator hD, ← integral_indicator (region_meas v t s c)]
    apply integral_mono (hfi.indicator hD) (hfi.indicator (region_meas v t s c))
    intro x
    by_cases hR : x ∈ region v t s c <;> by_cases hDx : x ∈ D
    · simp [hR, hDx]
    · simpa [hR, hDx] using hp x hR
    · simpa [hR, hDx] using hn x hR
    · simp [hR, hDx]
  have hE (A : Set (Fin d → ℝ)) : (∫ x in A, f x) = power v t A - K * errorMass v s A := by
    unfold f power errorMass
    rw [integral_sub (density_int v t).restrict ((mixture_int v s).const_mul K).restrict,
      integral_const_mul]
  rw [hE, hE] at hI
  change _ ≤ K * _
  linarith

lemma affine_fiber {d : ℕ} (v : ℝ≥0) (t s : Fin (d+1) → ℝ)
    (k : Fin (d+1)) (y : Fin d → ℝ) (a : ℝ) :
    affineScore v t s (k.insertNth a y) =
      ((s k - t k) * a + ((t k)^2 - (s k)^2) / 2 +
        ∑ i : Fin d, ((s (k.succAbove i) - t (k.succAbove i)) * y i +
          ((t (k.succAbove i))^2 - (s (k.succAbove i))^2) / 2)) / (v : ℝ) := by
  unfold affineScore
  rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

lemma fiber_strict {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (t : Fin (d+1) → ℝ) (s : Fin m → Fin (d+1) → ℝ)
    (j : Fin m) (k : Fin (d+1)) (hk : s j k ≠ t k) (y : Fin d → ℝ) :
    StrictConvexOn ℝ univ (fun a : ℝ => score v t s (k.insertNth a y)) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  refine ⟨convex_univ, ?_⟩
  intro x _ z _ hxz a b ha hb hab
  simp only [score, smul_eq_mul, Finset.mul_sum]
  have hlin (i : Fin m) :
      affineScore v t (s i) (k.insertNth (a*x+b*z) y) =
      a * affineScore v t (s i) (k.insertNth x y) +
        b * affineScore v t (s i) (k.insertNth z y) := by
    simp only [affine_fiber]
    rw [show b = 1-a by linarith]
    ring
  have hinj : affineScore v t (s j) (k.insertNth x y) ≠
      affineScore v t (s j) (k.insertNth z y) := by
    simp only [affine_fiber]
    intro h
    have h' := (div_left_inj' hv').mp h
    have hh : (s j k - t k) * (x-z) = 0 := by linarith
    exact (mul_ne_zero (sub_ne_zero.mpr hk) (sub_ne_zero.mpr hxz)) hh
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    rw [hlin]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  · refine ⟨j, Finset.mem_univ _, ?_⟩
    rw [hlin]
    exact strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hinj ha hb hab

lemma strict_level_finite {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f) (c : ℝ) :
    {x | f x = c}.Finite := by
  classical
  have no_three (x y z : ℝ) (hxy : x < y) (hyz : y < z)
      (hx : f x = c) (hy : f y = c) (hz : f z = c) : False := by
    let a := (z-y)/(z-x)
    let b := (y-x)/(z-x)
    have ha : 0 < a := div_pos (by linarith) (by linarith)
    have hb : 0 < b := div_pos (by linarith) (by linarith)
    have hden : z-x ≠ 0 := by linarith
    have hab : a+b = 1 := by dsimp [a,b]; field_simp; ring
    have hy' : a*x+b*z = y := by dsimp [a,b]; field_simp; ring
    have h := hf.2 (mem_univ x) (mem_univ z) (ne_of_lt (hxy.trans hyz)) ha hb hab
    simp only [smul_eq_mul, hy', hx, hy, hz, ← add_mul, hab, one_mul] at h
    exact (lt_irrefl c h)
  rcases ({x | f x = c} : Set ℝ).subsingleton_or_nontrivial with h | ⟨x,hx,y,hy,hne⟩
  · exact h.finite
  have htwo (a b : ℝ) (ha : f a = c) (hb : f b = c) (hab : a < b) :
      {x | f x = c} ⊆ {a,b} := by
    intro z hz
    change f z = c at hz
    rcases lt_trichotomy z a with hza | rfl | haz
    · exact (no_three z a b hza hab hz ha hb).elim
    · simp
    rcases lt_trichotomy z b with hzb | rfl | hbz
    · exact (no_three a z b haz hzb ha hz hb).elim
    · simp
    · exact (no_three a b z hab hbz ha hb hz).elim
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · exact ((finite_singleton _).insert _).subset (htwo x y hx hy hxy)
  · exact ((finite_singleton _).insert _).subset (htwo y x hy hx hyx)

lemma score_level_zero {m d : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    (t : Fin (d+1) → ℝ) (s : Fin m → Fin (d+1) → ℝ)
    (j : Fin m) (hj : s j ≠ t) (c : ℝ) :
    volume {x | score v t s x = c} = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, s j k ≠ t k := by
    by_contra h
    push Not at h
    exact hj (funext h)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) k
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) k).symm
  let A : Set (Fin (d+1) → ℝ) := {x | score v t s x = c}
  have hA : MeasurableSet A := (score_cont v t s).measurable (measurableSet_singleton c)
  change volume A = 0
  rw [← he.measure_preimage_equiv A]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (e.symm.measurable hA)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [] with y
  change volume {a : ℝ | score v t s (k.insertNth a y) = c} = 0
  exact (strict_level_finite (fiber_strict hv t s j k hk y) c).measure_zero _


lemma error_nonneg {m d : ℕ} [NeZero m] {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin m → Fin d → ℝ) (D : Set (Fin d → ℝ)) :
    0 ≤ errorMass v s D :=
  integral_nonneg fun x => (mixture_pos hv s x).le

lemma error_measure {m d : ℕ} [NeZero m] {v : ℝ≥0} (hv : v ≠ 0)
    (s : Fin m → Fin d → ℝ) (D : Set (Fin d → ℝ)) (hD : MeasurableSet D) :
    volume.withDensity (fun x => ENNReal.ofReal (mixture v s x)) D =
      ENNReal.ofReal (errorMass v s D) := by
  rw [withDensity_apply _ hD, errorMass,
    ofReal_integral_eq_lintegral_ofReal (mixture_int v s).restrict
      (ae_of_all _ fun x => (mixture_pos hv s x).le)]

lemma quantile {m d : ℕ} [NeZero m] {v : ℝ≥0} (hv : v ≠ 0)
    (t : Fin (d+1) → ℝ) (s : Fin m → Fin (d+1) → ℝ)
    (j : Fin m) (hj : s j ≠ t) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ errorMass v s (region v t s c) = ε := by
  let μ : Measure (Fin (d+1) → ℝ) :=
    volume.withDensity (fun x => ENNReal.ofReal (mixture v s x))
  have : IsProbabilityMeasure μ := ⟨by
    rw [show μ univ = ENNReal.ofReal (errorMass v s univ) from
      error_measure hv s _ MeasurableSet.univ]
    simp [errorMass, mixture_one hv]⟩
  let ν : Measure ℝ := μ.map (score v t s)
  have hmeas := (score_cont v t s).measurable
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hnull (c : ℝ) : ν {c} = 0 := by
    rw [show ν = μ.map (score v t s) from rfl, Measure.map_apply hmeas (measurableSet_singleton c)]
    exact withDensity_absolutelyContinuous _ _ (score_level_zero hv t s j hj c)
  have hcont : Continuous (cdf ν) := by
    apply continuous_iff_continuousAt.mpr
    intro c
    rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim,
      StieltjesFunction.rightLim_eq]
    have h := (cdf ν).measure_singleton c
    rw [measure_cdf, hnull, eq_comm, ENNReal.ofReal_eq_zero] at h
    exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) (by linarith)
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hε)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds hε')).exists
  obtain ⟨c, hc⟩ := intermediate_value_univ a b hcont
    (show ε ∈ Icc (cdf ν a) (cdf ν b) from ⟨ha.le, hb.le⟩)
  have hval : errorMass v s (region v t s c) = ε := by
    rw [cdf_eq_real, measureReal_def, show ν = μ.map (score v t s) from rfl,
      Measure.map_apply hmeas measurableSet_Iic] at hc
    change (μ (region v t s c)).toReal = ε at hc
    rw [show μ (region v t s c) = ENNReal.ofReal (errorMass v s (region v t s c)) from
      error_measure hv s _ (region_meas v t s c),
      ENNReal.toReal_ofReal (error_nonneg hv s _)] at hc
    exact hc
  refine ⟨c, ?_, hval⟩
  by_contra h
  have hempty : region v t s c = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_lt_of_ge (le_of_not_gt h)) ((score_pos v t s x).trans_le hx)
  rw [hempty, errorMass, setIntegral_empty] at hval
  linarith


def planarSet : Set (Fin 2 → ℝ) := {x | Real.exp (x 0) + Real.exp (x 1) ≤ 1}

lemma planar_nonpoly : ¬ Polyhedral planarSet := by
  classical
  rintro ⟨F, hF⟩
  have hbound (p : (Fin 2 → ℝ) × ℝ) (hp : p ∈ F) (x y : ℝ)
      (hxy : Real.exp x + Real.exp y ≤ 1) :
      p.1 0 * x + p.1 1 * y ≤ p.2 := by
    have hh : ![x,y] ∈ planarSet := by simpa [planarSet] using hxy
    rw [hF] at hh
    simpa [Fin.sum_univ_two] using hh p hp
  have hneg (x : ℝ) (hx : x < 0) :
      ∀ y ≤ Real.log (1 - Real.exp x), Real.exp x + Real.exp y ≤ 1 := by
    intro y hy
    have he := Real.exp_le_exp.mpr hy
    rw [Real.exp_log (sub_pos.mpr (Real.exp_lt_one_iff.mpr hx))] at he
    linarith
  have hevent : ∀ᶠ y : ℝ in atBot, ∀ p ∈ F, p.1 1 * y ≤ p.2 := by
    rw [Finset.eventually_all]
    intro p hp
    have hnon : 0 ≤ p.1 1 := by
      by_contra h
      have hn : p.1 1 < 0 := lt_of_not_ge h
      let y := min (Real.log (1 - Real.exp (-1))) ((p.2 + p.1 0) / p.1 1 - 1)
      have hxy := hneg (-1) (by norm_num) y (min_le_left _ _)
      have hb := hbound p hp (-1) y hxy
      have hy : y ≤ (p.2 + p.1 0) / p.1 1 - 1 := min_le_right _ _
      have hlt : y < (p.2 + p.1 0) / p.1 1 := by linarith
      have ht := (lt_div_iff_of_neg hn).mp hlt
      nlinarith
    rcases eq_or_lt_of_le hnon with heq | hpos
    · have hlim : ∀ x : ℝ, x < 0 → p.1 0 * x ≤ p.2 := by
        intro x hx
        have h := hbound p hp x _ (hneg x hx _ le_rfl)
        simpa [← heq] using h
      have ht : Tendsto (fun x : ℝ => p.1 0 * x) (𝓝[<] (0 : ℝ)) (𝓝 0) := by
        have hh : Continuous (fun x : ℝ => p.1 0 * x) := by fun_prop
        have hh' := hh.continuousAt.continuousWithinAt (s := Iio (0 : ℝ)) (x := 0)
        change Tendsto _ _ (𝓝 (p.1 0 * 0)) at hh'
        simpa using hh'
      have hp2 : 0 ≤ p.2 := le_of_tendsto ht (eventually_nhdsWithin_of_forall hlim)
      exact Eventually.of_forall fun y => by simpa [← heq] using hp2
    · filter_upwards [eventually_le_atBot (p.2 / p.1 1)] with y hy
      have := (le_div_iff₀ hpos).mp hy
      simpa [mul_comm] using this
  obtain ⟨y,hy⟩ := hevent.exists
  have hm : ![(0 : ℝ), y] ∈ planarSet := by
    rw [hF]
    intro p hp
    simpa [Fin.sum_univ_two] using hy p hp
  have hh : Real.exp 0 + Real.exp y ≤ 1 := by simpa [planarSet] using hm
  rw [Real.exp_zero] at hh
  linarith [Real.exp_pos y]

def planarSignals (j k : Fin 2) : ℝ := if j = k then 1 else 0

lemma planar_injective : Function.Injective planarSignals := by
  intro i j h
  by_contra hne
  have hh := congrFun h i
  simp [planarSignals, Ne.symm hne] at hh

lemma planar_ne (j : Fin 2) : planarSignals j ≠ 0 := by
  intro h
  have hh := congrFun h j
  simp [planarSignals] at hh

lemma planar_region :
    region 1 0 planarSignals (Real.exp (-(1/2 : ℝ))) = planarSet := by
  ext x
  have h0 : affineScore 1 0 (planarSignals 0) x = x 0 - 1/2 := by
    norm_num [affineScore, planarSignals, Fin.sum_univ_two, sub_eq_add_neg]
  have h1 : affineScore 1 0 (planarSignals 1) x = x 1 - 1/2 := by
    norm_num [affineScore, planarSignals, Fin.sum_univ_two, sub_eq_add_neg]
  simp only [region, planarSet, mem_ofPred_eq, score, Fin.sum_univ_two, h0, h1, Real.exp_sub]
  rw [← add_div, div_le_iff₀ (Real.exp_pos _), Real.exp_neg,
    inv_mul_cancel₀ (Real.exp_pos _).ne']

lemma planar_mass_pos :
    0 < errorMass 1 planarSignals planarSet := by
  unfold errorMass
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (mixture_pos one_ne_zero planarSignals x).le)
    (mixture_int 1 planarSignals).restrict,
    Function.support_eq_univ (fun x => (mixture_pos one_ne_zero planarSignals x).ne'), univ_inter]
  let U : Set (Fin 2 → ℝ) := {x | Real.exp (x 0) + Real.exp (x 1) < 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hne : U.Nonempty := by
    refine ⟨fun _ => -1, ?_⟩
    change Real.exp (-1) + Real.exp (-1) < 1
    rw [Real.exp_neg]
    have h := Real.add_one_lt_exp (show (1:ℝ) ≠ 0 by norm_num)
    rw [show (Real.exp 1)⁻¹ + (Real.exp 1)⁻¹ = 2 / Real.exp 1 by ring,
      div_lt_iff₀ (Real.exp_pos _)]
    linarith
  exact (hU.measure_pos volume hne).trans_le (measure_mono (show U ⊆ planarSet from fun x hx => by
    change Real.exp (x 0) + Real.exp (x 1) ≤ 1
    exact le_of_lt (show Real.exp (x 0) + Real.exp (x 1) < 1 from hx)))

lemma planar_mass_lt :
    errorMass 1 planarSignals planarSet < 1 := by
  have hpos : 0 < errorMass 1 planarSignals planarSetᶜ := by
    unfold errorMass
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun x => (mixture_pos one_ne_zero planarSignals x).le)
      (mixture_int 1 planarSignals).restrict,
      Function.support_eq_univ (fun x => (mixture_pos one_ne_zero planarSignals x).ne'), univ_inter]
    let U : Set (Fin 2 → ℝ) := {x | 1 < Real.exp (x 0) + Real.exp (x 1)}
    have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    have hne : U.Nonempty := by
      refine ⟨0, ?_⟩
      norm_num [U]
    exact (hU.measure_pos volume hne).trans_le (measure_mono (show U ⊆ planarSetᶜ from fun x hx => by
      change ¬ Real.exp (x 0) + Real.exp (x 1) ≤ 1
      exact not_le.mpr (show 1 < Real.exp (x 0) + Real.exp (x 1) from hx)))
  have hM : MeasurableSet planarSet := by
    rw [← planar_region]
    exact region_meas _ _ _ _
  have h := integral_add_compl hM (mixture_int 1 planarSignals)
  change errorMass 1 planarSignals planarSet + errorMass 1 planarSignals planarSetᶜ = _ at h
  rw [mixture_one one_ne_zero] at h
  linarith

end OMA.Aux_mo_119318

open OMA.S_mo_119318 OMA.Aux_mo_119318 in
theorem OMA.solution : type_of% @OMA.S_mo_119318.main := by
  constructor
  · intro d m v t s hv hs ε hε hε'
    constructor
    · obtain ⟨c,hc,he⟩ := quantile hv t s 0 (hs 0) hε hε'
      refine ⟨c,hc,region_meas _ _ _ _,he,?_⟩
      intro D hD
      simpa only [he] using optimal hv t s hc D hD
    · intro D hD hlt
      let δ := (errorMass v s D + ε) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith [error_nonneg hv s D]
      have hδε : δ < ε := by dsimp [δ]; linarith
      have hDδ : errorMass v s D < δ := by dsimp [δ]; linarith
      obtain ⟨c,hc,he⟩ := quantile hv t s 0 (hs 0) hδ (hδε.trans hε')
      refine ⟨c,region_meas _ _ _ _,he ▸ hδε,?_⟩
      have hop := optimal hv t s hc D hD
      rw [he] at hop
      have hK : 0 < ((m+1 : ℕ) : ℝ) / c := by positivity
      have hn := mul_neg_of_pos_of_neg hK (sub_neg.mpr hDδ)
      linarith
  · refine ⟨0,planarSignals,Real.exp (-(1/2:ℝ)),planar_injective,planar_ne,
      Real.exp_pos _,?_,?_,?_,?_⟩
    · rw [planar_region]
      exact planar_mass_pos
    · rw [planar_region]
      exact planar_mass_lt
    · rw [planar_region]
      exact planar_nonpoly
    · intro D hD hle
      have h := optimal (v := 1) one_ne_zero (0 : Fin 2 → ℝ) planarSignals
        (Real.exp_pos (-(1/2:ℝ))) D hD
      have hh := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ (2:ℝ) / Real.exp (-(1/2:ℝ)) by positivity) (sub_nonpos.mpr hle)
      norm_num at h
      linarith
