import OMAStatements.S_mo_457465
import Mathlib
-- ID: mo-457465
-- UTC: 2026-12-24T12:00:57Z
-- SHA: 2edfcd68f193413b5d8afb9b3f5c4e84af110dcc
-- Model: unknown

open MeasureTheory Real OMA.S_mo_457465

open scoped RealInnerProductSpace

set_option maxHeartbeats 8000000 in
theorem OMA.solution : type_of% @OMA.S_mo_457465.main := by
  have time_criterion (t : ℝ) (ht : 0 < t) (a : ℝ) :
      (∫⁻ s in Set.Ioo 0 t, ENNReal.ofReal (s ^ (-(1+a)/2))) < ⊤ ↔ a < 1 := by
    let f : ℝ → ℝ := fun s => s ^ (-(1+a)/2)
    have h : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 t)] f := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact Real.rpow_nonneg hs.1.le _
    rw [← hasFiniteIntegral_iff_ofReal h]
    have hm : Measurable f := by unfold f; fun_prop
    have he : HasFiniteIntegral f (volume.restrict (Set.Ioo 0 t)) ↔
        IntegrableOn f (Set.Ioo 0 t) := ⟨fun hf => ⟨hm.aestronglyMeasurable, hf⟩,
          fun hi => hi.hasFiniteIntegral⟩
    rw [he, intervalIntegral.integrableOn_Ioo_rpow_iff ht]
    constructor <;> intro ha <;> linarith

  have integrate_bound {d : ℕ} (N a t : ℝ) (ht : 0 < t) (ha : a + N < 1)
      (H : ∃ K : ℝ, ∀ s : ℝ, 0 < s → ∀ x z : E d,
        kerDiff d N s x z ≤ ENNReal.ofReal (K * s ^ (-(1+N+a)/2) * ‖z‖ ^ a)) :
      ∃ C : ℝ, ∀ x z : E d, duhamel d N t x z ≤ ENNReal.ofReal (C * ‖z‖ ^ a) := by
    obtain ⟨K,hK⟩ := H
    let w : ℝ → ENNReal := fun s => ENNReal.ofReal (s ^ (-(1+N+a)/2))
    let I := ∫⁻ s in Set.Ioo 0 t, w s
    have hi : I < ⊤ := by
      simpa only [I,w,add_assoc] using (time_criterion t ht (N+a)).mpr (by linarith)
    refine ⟨K * I.toReal, fun x z => ?_⟩
    rw [mul_right_comm, ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hi.ne]
    unfold I
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    apply (hK s hs.1 x z).trans
    rw [mul_right_comm, ENNReal.ofReal_mul' (Real.rpow_nonneg hs.1.le _)]

  have grad_formula (d : ℕ) (s : ℝ) (x y : E d) :
      gradHeat d s x y = (-heatKernel d s x y / (2*s)) • (x-y) := by
    unfold gradHeat
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq.neg.mul_const
      (4*s)⁻¹).exp.const_mul ((4 * π * s) ^ (-(d : ℝ) / 2))
    unfold heatKernel
    simp only [div_eq_mul_inv] at h ⊢
    convert h using 1 <;> try rfl
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
    ring

  -- Project onto the shift direction on the ball centered at twice the diffusion length.
  have ball_lower {d : ℕ} (u : E d) (hu : ‖u‖ = 1) (s N : ℝ)
      (hs : 0 < s) (hN : 1 ≤ N) (hr : 3 * √s ≤ 1) (z y : E d)
      (hz : 3 * √s ≤ ⟪u,z⟫) (hy : y ∈ Metric.ball ((2 * √s) • u) (√s)) :
      (4 * π * s) ^ (-(d : ℝ) / 2) * exp (-3) / (6*s) ≤
      ‖gradHeat d s (0 + z) y - gradHeat d s 0 y‖ * ‖y‖ ^ (-N) := by
    have hp := Real.sqrt_pos.2 hs
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hi := real_inner_le_norm u ((2 * √s) • u - y)
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      norm_sub_rev] at hi
    have hlow : √s ≤ ⟪u,y⟫ := by linarith
    have hhigh : ‖y‖ ≤ 3 * √s := by
      have hh := norm_sub_norm_le y ((2 * √s) • u)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu] at hh
      linarith
    have iy := real_inner_le_norm u y
    rw [hu, one_mul] at iy
    have yp : 0 < ‖y‖ := by linarith
    have hweight : (3 * √s)⁻¹ ≤ ‖y‖ ^ (-N) := by
      apply (inv_anti₀ yp hhigh).trans
      simpa [Real.rpow_neg (norm_nonneg y)] using Real.rpow_le_rpow_of_exponent_ge yp (hhigh.trans hr) (neg_le_neg hN)
    have hz' : ⟪u,gradHeat d s z y⟫ ≤ 0 := by
      rw [grad_formula, real_inner_smul_right, inner_sub_right]
      apply mul_nonpos_of_nonpos_of_nonneg _ (by linarith)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold heatKernel; positivity))
        (by positivity)
    let A := (4 * π * s) ^ (-(d : ℝ) / 2) * exp (-3)
    have he : A ≤ heatKernel d s 0 y := by
      unfold A heatKernel
      rw [zero_sub, norm_neg]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Real.exp_le_exp, le_div_iff₀ (by positivity)]
      nlinarith [sq_sqrt hs.le, pow_le_pow_left₀ yp.le hhigh 2]
    have hA : 0 < A := by unfold A; positivity
    have h0 : A / (2*s) * √s ≤ ⟪u,gradHeat d s 0 y⟫ := by
      rw [grad_formula, zero_sub, real_inner_smul_right, inner_neg_right, neg_div, neg_mul_neg]
      exact mul_le_mul (div_le_div_of_nonneg_right he (by positivity)) hlow hp.le
        (by unfold heatKernel; positivity)
    rw [zero_add, norm_sub_rev]
    have hh := real_inner_le_norm u (gradHeat d s 0 y - gradHeat d s z y)
    rw [inner_sub_right,hu,one_mul] at hh
    calc
      _ = A / (2*s) * √s * (3 * √s)⁻¹ := by change A / _ = _; field_simp; ring
      _ ≤ _ := mul_le_mul (by linarith) hweight (by positivity) (norm_nonneg _)

  -- The ball volume cancels the heat kernel prefactor, leaving a multiple of 1/s.
  have divergence (d : ℕ) (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (ht : 0 < t)
      (z : E d) (hz : z ≠ 0) : duhamel d N t 0 z = ⊤ := by
    let : Nontrivial (E d) := ⟨z,0,hz⟩
    let u := ‖z‖⁻¹ • z
    have hn := norm_pos_iff.mpr hz
    have hu : ‖u‖ = 1 := by simpa [u] using (norm_smul_inv_norm (𝕜 := ℝ) hz)
    have huz : ⟪u,z⟫ = ‖z‖ := by
      unfold u
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp
    let T := min t ((min 1 ‖z‖ / 3)^2)
    have hT : 0 < T := by unfold T; positivity
    let B := volume (Metric.ball (0 : E d) 1)
    have hB : B ≠ 0 := (Metric.measure_ball_pos volume (0 : E d) (by norm_num : (0:ℝ) < 1)).ne'
    let c := (4 * π) ^ (-(d : ℝ) / 2) * exp (-3) / 6
    have hc : 0 < c := by unfold c; positivity
    have hinf : (∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (s⁻¹)) = ⊤ := by
      have H := (time_criterion T hT 1).not.mpr (le_refl _ |>.not_gt)
      rw [not_lt, top_le_iff] at H
      convert H using 1
      norm_num [show -(1+(1:ℝ))/2 = -1 by norm_num,Real.rpow_neg_one]
    apply top_unique
    calc
      ⊤ = (ENNReal.ofReal c * B) * (∫⁻ s in Set.Ioo 0 T, ENNReal.ofReal (s⁻¹)) := by
        rw [hinf, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' hB)]
      _ ≤ ∫⁻ s in Set.Ioo 0 T, kerDiff d N s 0 z := by
        rw [← lintegral_const_mul _ (by fun_prop : Measurable (fun s : ℝ => ENNReal.ofReal s⁻¹))]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hp := hs.1
        have hr : 3 * √s ≤ min 1 ‖z‖ := by
          have h := Real.sqrt_le_sqrt (hs.2.le.trans (min_le_right _ _))
          rw [Real.sqrt_sq (by positivity)] at h
          linarith
        let D := Metric.ball ((2 * √s) • u) (√s)
        let A := (4 * π * s) ^ (-(d : ℝ) / 2) * exp (-3) / (6*s)
        have e : A * (√s)^d = c * s⁻¹ := by
          unfold A c
          rw [Real.mul_rpow (by positivity) hp.le, ← Real.rpow_natCast,
            Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le]
          rw [show -(d:ℝ)/2 = -(1/2*(d:ℝ)) by ring, Real.rpow_neg hp.le]
          field_simp
        calc
          _ = ∫⁻ _ in D, ENNReal.ofReal A := by
            rw [setLIntegral_const, Measure.addHaar_ball volume _ (Real.sqrt_nonneg _)]
            simp only [E, finrank_euclideanSpace_fin]
            rw [← mul_assoc, ← ENNReal.ofReal_mul' (by positivity), e,
              ENNReal.ofReal_mul hc.le]
            exact mul_right_comm _ _ _
          _ ≤ _ := by
            rw [← lintegral_indicator (show MeasurableSet D from measurableSet_ball)]
            apply lintegral_mono
            intro y
            by_cases hy : y ∈ D
            · rw [Set.indicator_of_mem hy]
              exact ENNReal.ofReal_le_ofReal (ball_lower u hu s N hp hN
                (le_min_iff.mp hr).1 z y (huz.symm ▸ (le_min_iff.mp hr).2) hy)
            rw [Set.indicator_of_notMem hy]
            exact bot_le
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono
        (Set.Ioo_subset_Ioo_right (min_le_left _ _)) le_rfl) le_rfl
  -- Order the radii and estimate the difference before integrating.
  have gaussian_difference {d : ℕ} (p q : E d) (hp : ‖p‖ ≤ ‖q‖) :
      ‖exp (-‖p‖^2/4) • p - exp (-‖q‖^2/4) • q‖ ≤
        32 * exp (-‖p‖^2/8) * min 1 ‖p-q‖ := by
    let a := exp (-‖p‖^2/4)
    let b := exp (-‖q‖^2/4)
    have ha : 0 < a := exp_pos _
    have hb : 0 < b := exp_pos _
    have hba : b ≤ a := by
      apply exp_le_exp.mpr
      nlinarith [norm_nonneg p]
    have haux (x : E d) :
        exp (-‖x‖^2/4) * (‖x‖^2 + 2) ≤ 16 * exp (-‖x‖^2/8) := by
      rw [show -‖x‖^2/8 = -‖x‖^2/4 + ‖x‖^2/8 by ring, exp_add]
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (‖x‖^2/8))
        (exp_pos (-‖x‖^2/4)).le, exp_pos (-‖x‖^2/4)]
    change ‖a • p - b • q‖ ≤ _
    rcases le_total 1 ‖p-q‖ with h|h
    · rw [min_eq_left h,mul_one]
      apply (norm_sub_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb]
      have aux (x : E d) : exp (-‖x‖^2/4) * ‖x‖ ≤ 16 * exp (-‖x‖^2/8) :=
        (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x‖-1)]) (exp_pos _).le).trans (haux x)
      have hq : exp (-‖q‖^2/8) ≤ exp (-‖p‖^2/8) :=
        exp_le_exp.mpr (by nlinarith [norm_nonneg p])
      unfold a b
      linarith [aux p, aux q]
    rw [min_eq_right h]
    have hab : a-b ≤ a * (‖p‖+1) * ‖p-q‖ := by
      have e : b = a * exp ((‖p‖^2-‖q‖^2)/4) := by
        unfold a b
        rw [← exp_add]; congr 1; ring
      have ht := norm_sub_norm_le q p
      rw [norm_sub_rev] at ht
      have hl : (‖q‖^2-‖p‖^2)/4 ≤ (‖p‖+1)*‖p-q‖ := by
        nlinarith [sq_nonneg (‖p‖+‖p-q‖), norm_nonneg (p-q),
          mul_nonneg (norm_nonneg p) (norm_nonneg (p-q)),
          pow_le_pow_left₀ (norm_nonneg q) (show ‖q‖ ≤ ‖p‖+‖p-q‖ by linarith) 2]
      rw [e,mul_assoc]
      nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp ((‖p‖^2-‖q‖^2)/4)) ha.le,
        mul_le_mul_of_nonneg_left hl ha.le]
    rw [show a • p - b • q = (a-b) • p + b • (p-q) by rw [sub_smul,smul_sub]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hb,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    calc
      _ ≤ a * (‖p‖+1) * ‖p-q‖ * ‖p‖ + a * ‖p-q‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hab (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hba (norm_nonneg _))
      _ = a * ((‖p‖+1)*‖p‖+1) * ‖p-q‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          _ ≤ a * (2*(‖p‖^2+2)) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖p‖-1)]) ha.le
          _ ≤ _ := by unfold a; linarith [haux p]
  -- Use the weight alone inside the unit ball and the translated Gaussian outside.
  have weighted_gaussian (d : ℕ) (N : ℝ) (hn : 0 ≤ N) (hd : N < d) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E d,
        (∫⁻ y : E d, ENNReal.ofReal (exp (-‖x-y‖^2/8) * ‖y‖ ^ (-N))) ≤
          ENNReal.ofReal C := by
    let g : E d → ℝ := fun y => exp (-‖y‖^2/8)
    let w : E d → ℝ := fun y => ‖y‖ ^ (-N)
    let D := Metric.ball (0 : E d) 1
    have hg : Integrable g := by
      have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := ((1/8 : ℝ) : ℂ)) (by norm_num) 0 (0 : E d)).norm
      convert h using 1
      ext y
      simp [g,Complex.norm_exp, ← Complex.ofReal_pow]
      ring
    have hdim : 1 ≤ d := by exact_mod_cast (show (0:ℝ) < d by linarith)
    have hw : IntegrableOn w D := by
      apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := N)
      · simpa [E] using hd
      · filter_upwards with y
        simp [w,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) (-N))]
      · exact (show Measurable w by unfold w; fun_prop).aestronglyMeasurable
      · simpa [E] using hdim
    let G := fun y => ENNReal.ofReal (g y)
    let W := fun y => ENNReal.ofReal (w y)
    let C := (∫⁻ y, G y) + ∫⁻ y in D, W y
    have hc : C ≠ ⊤ := ENNReal.add_ne_top.mpr
      ⟨((hasFiniteIntegral_iff_ofReal (f := g) (by filter_upwards with y; exact (exp_pos _).le)).mp hg.hasFiniteIntegral).ne,
        ((hasFiniteIntegral_iff_ofReal (f := w) (by filter_upwards with y; unfold w; positivity)).mp hw.integrable.hasFiniteIntegral).ne⟩
    refine ⟨C.toReal, ENNReal.toReal_nonneg, fun x => ?_⟩
    rw [ENNReal.ofReal_toReal hc]
    unfold C
    rw [← lintegral_sub_left_eq_self G x, ← lintegral_indicator (show MeasurableSet D from measurableSet_ball),
      ← lintegral_add_left (by unfold G g; fun_prop)]
    apply lintegral_mono
    intro y
    dsimp only
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy]
      apply le_add_left
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x-y‖]))
    · apply le_add_right
      apply ENNReal.ofReal_le_ofReal
      simp [D,Metric.mem_ball] at hy
      exact mul_le_of_le_one_right (exp_pos _).le (Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith))
  have grad_rescale (d : ℕ) (s : ℝ) (hs : 0 < s) (x y : E d) :
      gradHeat d s x y =
        (-((4*π) ^ (-(d:ℝ)/2) / 2 * s ^ (-(1+(d:ℝ))/2))) •
        (exp (-‖(√s)⁻¹ • (x-y)‖^2/4) • ((√s)⁻¹ • (x-y))) := by
    rw [grad_formula, heatKernel, smul_smul, smul_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), mul_pow, inv_pow, Real.sq_sqrt hs.le,
      Real.mul_rpow (by positivity) hs.le,
      show -(1+(d:ℝ))/2 = -(d:ℝ)/2 + 1/2 - 1 by ring,
      Real.rpow_sub hs, Real.rpow_add hs, Real.rpow_one, ← Real.sqrt_eq_rpow]
    congr 1
    rw [show -(s⁻¹ * ‖x-y‖^2)/4 = -‖x-y‖^2/(4*s) by field_simp]
    field_simp

  -- Rescale by the diffusion length and use min(1,u) ≤ u^a.
  have spatial (d : ℕ) (N : ℝ) (hn : 0 ≤ N) (hd : N < d)
      (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
      ∃ K : ℝ, ∀ s : ℝ, 0 < s → ∀ x z : E d,
        kerDiff d N s x z ≤ ENNReal.ofReal (K * s ^ (-(1+N+a)/2) * ‖z‖ ^ a) := by
    obtain ⟨C,hC,H⟩ := weighted_gaussian d N hn hd
    let L := (4*π) ^ (-(d:ℝ)/2) / 2
    have hL : 0 < L := by unfold L; positivity
    refine ⟨L * 32 * (C+C), fun s hs x z => ?_⟩
    let r := (√s)⁻¹
    have hr : 0 < r := by unfold r; positivity
    let G := fun (v y : E d) => ENNReal.ofReal (exp (-‖v-y‖^2/8) * ‖y‖ ^ (-N))
    have hm (v : E d) : Measurable (G v) := by unfold G; fun_prop
    have hI (v : E d) : (∫⁻ y : E d, G v (r • y)) ≤
        ENNReal.ofReal ((r ^ d)⁻¹) * ENNReal.ofReal C := by
      rw [← lintegral_map (hm v) (by fun_prop : Measurable (fun y : E d => r • y)),
        Measure.map_addHaar_smul volume hr.ne',lintegral_smul_measure,
        abs_of_pos (by positivity)]
      simp only [E, finrank_euclideanSpace_fin,smul_eq_mul]
      exact mul_le_mul_right (H v) _
    let M := L * s ^ (-(1+(d:ℝ))/2) * 32 * (r*‖z‖)^a * r^N
    have hM : 0 ≤ M := by unfold M; positivity
    let v := r • (x+z)
    let w := r • x
    calc
      _ ≤ ∫⁻ y : E d, ENNReal.ofReal M * (G v (r • y) + G w (r • y)) := by
        apply lintegral_mono
        intro y
        dsimp only [G]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hM]
        apply ENNReal.ofReal_le_ofReal
        let p := v - r • y
        let q := w - r • y
        let F := fun u : E d => exp (-‖u‖^2/4) • u
        have hh : ‖F p - F q‖ ≤ 32 * (exp (-‖p‖^2/8) + exp (-‖q‖^2/8)) * min 1 ‖p-q‖ := by
          rcases le_total ‖p‖ ‖q‖ with h|h
          · apply (gaussian_difference p q h).trans
            gcongr
            exact le_add_of_nonneg_right (exp_pos _).le
          · rw [norm_sub_rev,norm_sub_rev p]
            apply (gaussian_difference q p h).trans
            gcongr
            exact le_add_of_nonneg_left (exp_pos _).le
        have he : ‖p-q‖ = r*‖z‖ := by
          unfold p q v w
          rw [sub_sub_sub_cancel_right, ← smul_sub,add_sub_cancel_left,norm_smul,
            Real.norm_eq_abs,abs_of_pos hr]
        rw [he] at hh
        have hi : min 1 (r*‖z‖) ≤ (r*‖z‖)^a := by
          rcases le_total 1 (r*‖z‖) with h|h
          · exact (min_le_left _ _).trans (one_le_rpow h ha)
          apply (min_le_right _ _).trans
          rcases (show 0 ≤ r*‖z‖ by positivity).eq_or_lt with h0|h0
          · rw [← h0]; positivity
          simpa using Real.rpow_le_rpow_of_exponent_ge h0 h ha'
        have hF := hh.trans (mul_le_mul_of_nonneg_left hi (by positivity))
        rw [grad_rescale d s hs, grad_rescale d s hs, ← smul_sub, norm_smul,
          Real.norm_eq_abs,abs_neg,abs_of_pos (by positivity),smul_sub _ (x+z) y,smul_sub _ x y]
        change L * s ^ (-(1+(d:ℝ))/2) * ‖F p - F q‖ * ‖y‖ ^ (-N) ≤ _
        apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF
          (by positivity : 0 ≤ L * s ^ (-(1+(d:ℝ))/2))) (by positivity : 0 ≤ ‖y‖ ^ (-N))).trans
        rw [norm_smul r y, Real.norm_eq_abs, abs_of_pos hr,
          Real.mul_rpow hr.le (norm_nonneg y), Real.rpow_neg hr.le]
        unfold M p q
        have hrr : 0 < r^N := by positivity
        exact le_of_eq (by field_simp)
      _ ≤ ENNReal.ofReal M * (ENNReal.ofReal ((r ^ d)⁻¹) * ENNReal.ofReal C +
          ENNReal.ofReal ((r ^ d)⁻¹) * ENNReal.ofReal C) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left (show Measurable (fun y : E d => G v (r • y)) from (hm v).comp (by fun_prop : Measurable (fun y : E d => r • y)))]
        exact mul_le_mul_right (add_le_add (hI v) (hI w)) _
      _ = _ := by
        rw [← mul_add, ← ENNReal.ofReal_add hC hC, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hM]
        congr 1
        have er : r = s ^ (-(1:ℝ)/2) := by
          unfold r
          rw [Real.sqrt_eq_rpow,neg_div,Real.rpow_neg hs.le]
        unfold M
        rw [Real.mul_rpow hr.le (norm_nonneg z), ← Real.rpow_natCast,
          ← Real.rpow_neg hr.le, er, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le,
          ← Real.rpow_mul hs.le]
        have eq : -(1+N+a)/2 = -(1+(d:ℝ))/2 + (-1/2)*a + (-1/2)*N + (-1/2)*(-(d:ℝ)) := by ring
        rw [eq,Real.rpow_add hs,Real.rpow_add hs,Real.rpow_add hs]
        ring

  refine ⟨?_, fun t ht a _ => time_criterion t ht a, ?_, ?_⟩
  · intro d hd a ha ha'
    simpa only [kerDiff,neg_zero,Real.rpow_zero,mul_one,add_zero] using
      spatial d 0 le_rfl (by exact_mod_cast (show 0 < d from hd)) a ha ha'
  · intro d hd t ht a ha ha'
    have h := integrate_bound 0 a t ht (by linarith)
      (spatial d 0 le_rfl (by exact_mod_cast (show 0 < d from hd)) a ha.le ha'.le)
    simpa only [duhamel,kerDiff,neg_zero,Real.rpow_zero,mul_one] using h
  · intro d N hn hd
    refine ⟨spatial d N hn.le hd, ?_, divergence d N⟩
    intro t ht a ha ha'
    exact integrate_bound N a t ht ha' (spatial d N hn.le hd a ha.le (by linarith))
