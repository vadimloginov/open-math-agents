import OMAStatements.S_mo_421680
import Mathlib

-- Problem: mo-421680
-- Upstream: https://mathoverflow.net/questions/421680
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_421680

open OMA.S_mo_421680
open Filter Set
open scoped Topology

private theorem derivative_value {F : ℝ → ℝ} {x v w : ℝ}
    (hd : HasDerivAt F v x) (he : w = v) : HasDerivAt F w x := by
  rwa [he]

private theorem metric_expansion (k l f g h s : ℝ) :
    normalDeformMetricDet k l f g h s =
      (1 - s * f * k) ^ 2 * (1 - s * f * l) ^ 2 +
      s ^ 2 * g ^ 2 * (1 - s * f * l) ^ 2 +
      s ^ 2 * h ^ 2 * (1 - s * f * k) ^ 2 := by
  unfold normalDeformMetricDet
  ring

private theorem sqrt_quartic (a b c d : ℝ) :
    let P := fun s : ℝ => 1 + a * s + b * s ^ 2 + c * s ^ 3 + d * s ^ 4
    HasDerivAt (fun s => Real.sqrt (P s)) (a / 2) 0 ∧
      ∃ (J' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ s : ℝ, |s| < δ → HasDerivAt (fun s => Real.sqrt (P s)) (J' s) s) ∧
        HasDerivAt J' (b - a ^ 2 / 4) 0 := by
  dsimp only
  let P := fun s : ℝ => 1 + a * s + b * s ^ 2 + c * s ^ 3 + d * s ^ 4
  let Q := fun s : ℝ => a + 2 * b * s + 3 * c * s ^ 2 + 4 * d * s ^ 3
  have hp (s : ℝ) : HasDerivAt P (Q s) s := by
    have H := ((((hasDerivAt_id s).const_mul a).const_add 1).add
      (((hasDerivAt_id s).pow 2).const_mul b)).add
      (((hasDerivAt_id s).pow 3).const_mul c)
    refine derivative_value (F := P) (H.add (((hasDerivAt_id s).pow 4).const_mul d)) ?_
    dsimp [Q, id]
    ring
  have hq : HasDerivAt Q (2 * b) 0 := by
    have H := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * b)).const_add a).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3 * c))
    refine derivative_value (F := Q)
      (H.add (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (4 * d))) ?_
    norm_num [id]
  have p0 : P 0 = 1 := by simp [P]
  have q0 : Q 0 = a := by simp [Q]
  have H0 : HasDerivAt (fun s => Real.sqrt (P s)) (a / 2) 0 := by
    simpa [p0, q0] using (hp 0).sqrt (by rw [p0]; norm_num)
  have he : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < P s :=
    (hp 0).continuousAt.eventually (eventually_gt_nhds (by rw [p0]; norm_num))
  obtain ⟨δ, hδ, hpos⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨H0, (fun s => Q s / (2 * Real.sqrt (P s))), δ, hδ, ?_, ?_⟩
  · intro s hs
    exact (hp s).sqrt (hpos s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).ne'
  · have H := hq.div (H0.const_mul 2) (by rw [p0]; norm_num)
    refine derivative_value (F := fun s => Q s / (2 * Real.sqrt (P s))) H ?_
    rw [p0, q0, Real.sqrt_one]
    ring

private theorem normal_variations (k l f g h : ℝ) :
    HasDerivAt (normalAreaElement k l f g h) (-(f * (k + l))) 0 ∧
      ∃ (J' : ℝ → ℝ) (δ : ℝ), 0 < δ ∧
        (∀ s : ℝ, |s| < δ → HasDerivAt (normalAreaElement k l f g h) (J' s) s) ∧
        HasDerivAt J' (g ^ 2 + h ^ 2 + 2 * k * l * f ^ 2) 0 := by
  let a := -2 * f * (k + l)
  let b := f ^ 2 * (k ^ 2 + l ^ 2 + 4 * k * l) + g ^ 2 + h ^ 2
  let c := -2 * f ^ 3 * k * l * (k + l) - 2 * f * (g ^ 2 * l + h ^ 2 * k)
  let d := f ^ 4 * k ^ 2 * l ^ 2 + f ^ 2 * (g ^ 2 * l ^ 2 + h ^ 2 * k ^ 2)
  have heq : (fun s : ℝ => Real.sqrt (1 + a * s + b * s ^ 2 + c * s ^ 3 + d * s ^ 4)) =
      normalAreaElement k l f g h := by
    funext s
    unfold normalAreaElement
    rw [metric_expansion]
    congr 1
    dsimp [a, b, c, d]
    ring
  have ha : a / 2 = -(f * (k + l)) := by dsimp [a]; ring
  have hb : b - a ^ 2 / 4 = g ^ 2 + h ^ 2 + 2 * k * l * f ^ 2 := by
    dsimp [a, b]
    ring
  simpa only [heq, ha, hb] using sqrt_quartic a b c d

private theorem stationary_level (A A' : ℝ → ℝ) (c : ℝ)
    (hA : ∀ s : ℝ, HasDerivAt A (A' s) s) (h0 : A' 0 = 0)
    (hc : c ≠ 0) (hA' : HasDerivAt A' c 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, |s| < η → s ≠ 0 → A s ≠ A 0 := by
  have he : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s⁻¹ * A' s ≠ 0 := by
    simpa [zero_add, h0, smul_eq_mul] using
      hA'.tendsto_slope_zero.eventually (eventually_ne_nhds hc)
  have he' : ∀ᶠ s in 𝓝 (0 : ℝ), s ≠ 0 → A' s ≠ 0 :=
    (eventually_nhdsWithin_iff.mp he).mono fun s hs hne =>
      fun hz => hs (by simpa using hne) (by simp [hz])
  obtain ⟨η, hη, huv⟩ := Metric.eventually_nhds_iff_ball.mp he'
  have ha (u : ℝ) (hu : |u| < η) (hne : u ≠ 0) : A' u ≠ 0 :=
    huv u (by simpa [Metric.mem_ball, Real.dist_eq] using hu) hne
  have hcont : Continuous A := continuous_iff_continuousAt.mpr fun s => (hA s).continuousAt
  refine ⟨η, hη, fun s hs hne heq => ?_⟩
  obtain hneg | hpos := hne.lt_or_gt
  · obtain ⟨u, ⟨h₁, h₂⟩, hz⟩ :=
      exists_hasDerivAt_eq_zero hneg hcont.continuousOn heq (fun u _ => hA u)
    exact ha u (abs_lt.mpr ⟨lt_trans (abs_lt.mp hs).1 h₁, lt_trans h₂ hη⟩) h₂.ne hz
  · obtain ⟨u, ⟨h₁, h₂⟩, hz⟩ :=
      exists_hasDerivAt_eq_zero hpos hcont.continuousOn heq.symm (fun u _ => hA u)
    exact ha u (abs_lt.mpr ⟨by linarith, h₂.trans (abs_lt.mp hs).2⟩) h₁.ne' hz

private theorem first_integral :
    (∫ θ in (0 : ℝ)..Real.pi, 2 * Real.cos θ * Real.sin θ) = 0 := by
  have hd (θ : ℝ) : HasDerivAt (fun x => Real.sin x ^ 2)
      (2 * Real.cos θ * Real.sin θ) θ := by
    refine derivative_value (F := fun x => Real.sin x ^ 2)
      ((Real.hasDerivAt_sin θ).pow 2) ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.sin x ^ 2)
    (fun x _ => hd x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private theorem sphere_theta (s θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun x => sphereDeform s x φ i) (sphereDeformDθ s θ φ i) θ := by
  have hr := ((Real.hasDerivAt_cos θ).const_mul s).const_add 1
  have hxy := hr.mul (Real.hasDerivAt_sin θ)
  fin_cases i
  · refine derivative_value (F := fun x => sphereDeform s x φ 0)
      (hxy.mul_const (Real.cos φ)) ?_
    change ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.cos φ = _
    ring
  · refine derivative_value (F := fun x => sphereDeform s x φ 1)
      (hxy.mul_const (Real.sin φ)) ?_
    change ((1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2) * Real.sin φ = _
    ring
  · refine derivative_value (F := fun x => sphereDeform s x φ 2)
      (hr.mul (Real.hasDerivAt_cos θ)) ?_
    change -(1 + 2 * s * Real.cos θ) * Real.sin θ = _
    ring

private theorem sphere_phi (s θ φ : ℝ) (i : Fin 3) :
    HasDerivAt (fun x => sphereDeform s θ x i) (sphereDeformDφ s θ φ i) φ := by
  fin_cases i
  · refine derivative_value (F := fun x => sphereDeform s θ x 0)
      ((Real.hasDerivAt_cos φ).const_mul ((1 + s * Real.cos θ) * Real.sin θ)) ?_
    change -((1 + s * Real.cos θ) * Real.sin θ * Real.sin φ) = _
    ring
  · exact (Real.hasDerivAt_sin φ).const_mul ((1 + s * Real.cos θ) * Real.sin θ)
  · exact hasDerivAt_const φ _

private theorem sphere_metric (s θ φ : ℝ) :
    vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDθ s θ φ) *
      vecDot3 (sphereDeformDφ s θ φ) (sphereDeformDφ s θ φ) -
      vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDφ s θ φ) ^ 2 =
      (1 + s * Real.cos θ) ^ 2 * (1 + 2 * s * Real.cos θ + s ^ 2) * Real.sin θ ^ 2 := by
  let a := (1 + s * Real.cos θ) * Real.cos θ - s * Real.sin θ ^ 2
  let b := -(1 + 2 * s * Real.cos θ) * Real.sin θ
  let r := (1 + s * Real.cos θ) * Real.sin θ
  have hφ := Real.sin_sq_add_cos_sq φ
  have hθ := Real.sin_sq_add_cos_sq θ
  have h₁ : vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDθ s θ φ) = a ^ 2 + b ^ 2 := by
    change a * Real.cos φ * (a * Real.cos φ) +
      a * Real.sin φ * (a * Real.sin φ) + b * b = a ^ 2 + b ^ 2
    linear_combination a ^ 2 * hφ
  have h₂ : vecDot3 (sphereDeformDφ s θ φ) (sphereDeformDφ s θ φ) = r ^ 2 := by
    change -(r * Real.sin φ) * -(r * Real.sin φ) +
      r * Real.cos φ * (r * Real.cos φ) + 0 * 0 = r ^ 2
    linear_combination r ^ 2 * hφ
  have h₃ : vecDot3 (sphereDeformDθ s θ φ) (sphereDeformDφ s θ φ) = 0 := by
    change a * Real.cos φ * -(r * Real.sin φ) +
      a * Real.sin φ * (r * Real.cos φ) + b * 0 = 0
    ring
  have h₄ : a ^ 2 + b ^ 2 = 1 + 2 * s * Real.cos θ + s ^ 2 := by
    calc
      a ^ 2 + b ^ 2 =
          ((1 + s * Real.cos θ) ^ 2 + s ^ 2 * Real.sin θ ^ 2) *
            (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
        dsimp [a, b]
        ring
      _ = _ := by
        rw [hθ, mul_one]
        linear_combination s ^ 2 * hθ
  rw [h₁, h₂, h₃, h₄]
  dsimp [r]
  ring

private theorem sphere_area (s : ℝ) (hs : |s| < 1) :
    sphereDeformArea s = 4 * Real.pi * (1 + (2 / 3) * s ^ 2 - (1 / 15) * s ^ 4) := by
  unfold sphereDeformArea
  by_cases hz : s = 0
  · subst s
    simp
    ring
  have hbounds := abs_lt.mp hs
  let P := fun x : ℝ => 1 + 2 * s * Real.cos x + s ^ 2
  let u := fun x : ℝ => Real.sqrt (P x)
  let F := fun x : ℝ => -(u x ^ 5 / 5 + (1 - s ^ 2) * (u x ^ 3 / 3)) / (2 * s)
  have hP (x : ℝ) : 0 < P x := by
    have hb : -|s| ≤ s * Real.cos x := by
      have hh : |s * Real.cos x| ≤ |s| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg s) (Real.abs_cos_le_one x)
      linarith [neg_abs_le (s * Real.cos x)]
    have hh : 0 < (1 - |s|) ^ 2 := by positivity
    have hs2 : |s| ^ 2 = s ^ 2 := sq_abs s
    dsimp [P]
    nlinarith only [hb, hh, hs2]
  have hd (x : ℝ) :
      HasDerivAt F ((1 + s * Real.cos x) * u x * Real.sin x) x := by
    have hp : HasDerivAt P (2 * s * -Real.sin x) x :=
      (((Real.hasDerivAt_cos x).const_mul (2 * s)).const_add 1).add_const (s ^ 2)
    have hu : HasDerivAt u ((2 * s * -Real.sin x) / (2 * u x)) x :=
      hp.sqrt (hP x).ne'
    have h := ((((hu.pow 5).div_const 5).add
      (((hu.pow 3).div_const 3).const_mul (1 - s ^ 2))).neg).div_const (2 * s)
    have hupos : 0 < u x := Real.sqrt_pos.2 (hP x)
    have hu2 : u x ^ 2 = P x := Real.sq_sqrt (hP x).le
    refine derivative_value (F := F) h ?_
    have hrewrite : 2 * (1 + s * Real.cos x) = u x ^ 2 + 1 - s ^ 2 := by
      rw [hu2]
      simp only [P]
      ring
    field_simp [hz, hupos.ne']
    linear_combination (15 * u x ^ 2 * Real.sin x) * hrewrite
  change 2 * Real.pi * (∫ x in (0 : ℝ)..Real.pi,
    (1 + s * Real.cos x) * u x * Real.sin x) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by dsimp [u, P]; fun_prop) _ _)]
  have he₀ : u 0 = 1 + s := by
    dsimp [u, P]
    rw [Real.cos_zero, show 1 + 2 * s * 1 + s ^ 2 = (1 + s) ^ 2 by ring,
      Real.sqrt_sq (by linarith [hbounds.1])]
  have heπ : u Real.pi = 1 - s := by
    dsimp [u, P]
    rw [Real.cos_pi, show 1 + 2 * s * (-1) + s ^ 2 = (1 - s) ^ 2 by ring,
      Real.sqrt_sq (by linarith [hbounds.2])]
  dsimp only [F]
  rw [he₀, heπ]
  field_simp [hz]
  ring

private theorem sphere_area_gt (s : ℝ) (hs : |s| < 1) (hne : s ≠ 0) :
    sphereDeformArea 0 < sphereDeformArea s := by
  rw [sphere_area 0 (by norm_num), sphere_area s hs]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have hsq : s ^ 2 < 1 := by
    simpa using (sq_lt_sq.mpr (by simpa using hs : |s| < |(1 : ℝ)|))
  have hprod : 0 < s ^ 2 * (10 - s ^ 2) :=
    mul_pos (sq_pos_of_ne_zero hne) (by linarith)
  nlinarith only [hprod]

end OMA.Aux_mo_421680

theorem OMA.solution : type_of% @OMA.S_mo_421680.main := by
  open OMA.Aux_mo_421680 in
  refine ⟨?_, ?_, ⟨first_integral, ?_⟩, ⟨sphere_area, sphere_area_gt, ?_⟩⟩
  · intro k l f g h
    exact ⟨metric_expansion k l f g h, normal_variations k l f g h⟩
  · intro A A' c hA h0 hc hA'
    obtain ⟨η, hη, hlevel⟩ := stationary_level A A' c hA h0 hc hA'
    refine ⟨η, hη, hlevel, fun β t ht heq hne => ?_⟩
    exact (mul_eq_zero.mp (not_ne_iff.mp (fun h => hlevel _ ht h heq))).resolve_left hne
  · intro s θ φ
    exact ⟨sphere_theta s θ φ, sphere_phi s θ φ, sphere_metric s θ φ⟩
  · intro β t ht heq hne
    have hz : t * β t = 0 := by
      by_contra h
      exact (ne_of_lt (sphere_area_gt _ ht h)) heq.symm
    exact (mul_eq_zero.mp hz).resolve_left hne
