import OMAStatements.S_mo_427058
import Mathlib

-- ID: mo-427058
-- UTC: 2026-12-22T13:29:55Z
-- SHA: d64fc0351ed1104883ce044a3e986884d333f34b
-- Model: GPT-6

open OMA.S_mo_427058 MeasureTheory
open scoped ContDiff RealInnerProductSpace SchwartzMap

-- The remaining analytic input is the uniform quadratic estimate for δ = 0.
-- Both integrations below are rescaled separately, without interchanging them.
theorem OMA.partial_1 {d : ℕ} {h r : ℝ} (hr : 0 < r)
    (a : Phase d → ℝ) (u v : 𝓢(Space d, ℂ)) (hv : ∀ x, v x = u (r • x))
    (x : Space d) :
    weylOp (h / r ^ 2) (fun z => a (r • z)) v x = weylOp h a u (r • x) := by
  let F := fun (ξ y : Space d) =>
    Complex.exp (Complex.I * ((⟪r • x - y, ξ⟫ / h : ℝ) : ℂ)) *
      (a ((1 / 2 : ℝ) • (r • x + y), ξ) : ℂ) * u y
  have he (ξ y : Space d) :
      Complex.exp (Complex.I * ((⟪x - y, ξ⟫ / (h / r ^ 2) : ℝ) : ℂ)) *
        (a (r • ((1 / 2 : ℝ) • (x + y), ξ)) : ℂ) * v y = F (r • ξ) (r • y) := by
    have e : ⟪x - y, ξ⟫ / (h / r ^ 2) = ⟪r • x - r • y, r • ξ⟫ / h := by
      rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, div_div_eq_mul_div]
      ring
    simp only [F, e, hv, Prod.smul_mk, smul_comm r (1 / 2 : ℝ), smul_add]
  have hi (ξ : Space d) := Measure.integral_comp_smul_of_nonneg volume (F (r • ξ)) r
    (hR := hr.le)
  have ho := Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => ∫ y, F ξ y) r (hR := hr.le)
  unfold weylOp
  simp only [he, hi]
  rw [integral_smul, ho]
  simp only [Space, finrank_euclideanSpace_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  change _ = _ * (∫ ξ, ∫ y, F ξ y)
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, mul_pow, div_pow]
  rw [← pow_mul (↑r : ℂ) 2 d, mul_comm 2 d, pow_mul]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem OMA.partial_2 {d : ℕ} {h δ : ℝ} {C : ℕ → ℝ} {a : Phase d → ℝ}
    (hh : 0 < h) (ha : InSymbolClass δ C h a) (t : ℝ) :
    InSymbolClass 0 C t (fun z => a ((h ^ δ) • z)) := by
  let L : Phase d →L[ℝ] Phase d := (h ^ δ) • ContinuousLinearMap.id ℝ _
  have hr := Real.rpow_pos_of_pos hh δ
  have hL : ‖L‖ ≤ h ^ δ := by
    dsimp [L]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  refine ⟨ha.1.comp L.contDiff, fun k z => ?_⟩
  change ‖iteratedFDeriv ℝ k (a ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right ha.1 z (i := k) (by exact_mod_cast le_top (a := (k : ℕ∞)))]
  refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, neg_zero, zero_mul]
  refine (mul_le_mul (ha.2 k (L z)) (pow_le_pow_left₀ (norm_nonneg _) hL k)
    (by positivity) ((norm_nonneg _).trans (ha.2 k (L z)))).trans ?_
  change C k * h ^ (-δ * (k : ℝ)) * (h ^ δ) ^ k ≤ C k * t ^ (0 : ℝ)
  rw [Real.rpow_zero, Real.rpow_mul_natCast hh.le, Real.rpow_neg hh.le, inv_pow, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k hr.ne')]

theorem OMA.partial_3
    (base : ∀ (d : ℕ) (C : ℕ → ℝ), (∀ k, 0 ≤ C k) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ b : Phase d → ℝ, InSymbolClass 0 C t b → ∀ v : 𝓢(Space d, ℂ),
          MemLp (weylOp t b v) 2 volume ∧
          l2Norm (weylOp t b v) ≤ (supNorm b + K * t ^ 2) * l2Norm v) :
    type_of% @OMA.S_mo_427058.main := by
  intro d δ _ hδ C hC
  obtain ⟨K, hK, bound⟩ := base d C hC
  refine ⟨K, hK, ?_⟩
  intro a ha h hh h1 u
  let r := h ^ δ
  have hr : 0 < r := Real.rpow_pos_of_pos hh _
  let t := h / r ^ 2
  have ht : t = h ^ (1 - 2 * δ) := by
    rw [Real.rpow_sub hh, Real.rpow_one, mul_comm 2 δ,
      show δ * 2 = δ * ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul_natCast hh.le]
  have ht1 : t ≤ 1 := ht.trans_le (Real.rpow_le_one hh.le h1 (by linarith))
  have ht2 : t ^ 2 = Real.rpow h (2 - 4 * δ) := by
    rw [ht, ← Real.rpow_mul_natCast hh.le, Real.rpow_eq_pow]
    congr 1
    push_cast
    ring
  let e : Space d ≃L[ℝ] Space d := Units.mk0 r hr.ne' • ContinuousLinearEquiv.refl ℝ _
  let v : 𝓢(Space d, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e u
  let b := fun z : Phase d => a h (r • z)
  have hb : supNorm b = supNorm (a h) := by
    unfold supNorm
    congr 1
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨r • z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨r⁻¹ • z, by simp only [b, smul_inv_smul₀ hr.ne']⟩
  obtain ⟨hm, hn⟩ := bound t (div_pos hh (sq_pos_of_pos hr)) ht1 b
    (OMA.partial_2 hh (ha h hh h1) t) v
  let w := weylOp h (a h) u
  have hw : weylOp t b v = fun x => w (r • x) :=
    funext (OMA.partial_1 hr (a h) u v (fun _ => rfl))
  rw [hw] at hm hn
  constructor
  · let g := (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')) :
      Space d ≃ₜ Space d).toMeasurableEquiv
    have hm' : MemLp (fun x => w (r • x)) 2 (Measure.map g volume) := by
      change MemLp _ _ (Measure.map (fun x : Space d => r⁻¹ • x) volume)
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne')]
      exact hm.smul_measure ENNReal.ofReal_ne_top
    have hcomp := g.memLp_map_measure_iff.mp hm'
    change MemLp (fun x => w (r • r⁻¹ • x)) 2 volume at hcomp
    simpa only [smul_inv_smul₀ hr.ne'] using hcomp
  · have scale (f : Space d → ℂ) : l2Norm (fun x => f (r • x)) =
        Real.sqrt ((r ^ d)⁻¹) * l2Norm f := by
      unfold l2Norm
      rw [Measure.integral_comp_smul_of_nonneg volume (fun x => ‖f x‖ ^ 2) r (hR := hr.le)]
      simp only [Space, finrank_euclideanSpace_fin, smul_eq_mul, Real.sqrt_mul (by positivity : 0 ≤ (r ^ d)⁻¹)]
    have hv : l2Norm v = l2Norm (fun x => u (r • x)) := rfl
    rw [hb, ht2, hv, scale, scale, mul_left_comm (supNorm _ + _)] at hn
    exact le_of_mul_le_mul_left hn (by positivity)

