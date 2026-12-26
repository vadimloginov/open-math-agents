import OMAStatements.S_arxiv_2608_11726
-- ID: arxiv-2608.11726
-- UTC: 2026-12-26T13:52:18Z
-- SHA: d0f0eb51f7c82dcff92f7cc18b98319e70fbec3e
-- Model: GPT-6
-- A two-point estimate for the exponential image of the punctured Lie ball.
-- The square on the right loses the rank gain required by the conjecture.
open OMA.S_arxiv_2608_11726 Metric
open scoped Matrix.Norms.Frobenius NNReal
variable {n : ℕ} {H : Subgroup (Matrix.unitaryGroup (Fin n) ℝ)}
  {A : Set (Mat n)} {ρ : ℝ}

theorem OMA.partial_1 (h : isArcKakeya (matrices H) A ρ)
    (X : Mat n) (hx : X ∈ lieAlgebra (matrices H)) (hp : 0 < ‖X‖) (hr : ‖X‖ ≤ ρ / 2) :
    ∃ a ∈ A, ∃ b ∈ A, star a * b = NormedSpace.exp X := by
  let Y := ‖X‖⁻¹ • X
  have hy : Y ∈ lieAlgebra (matrices H) := by
    intro t
    unfold Y
    rw [smul_smul]
    exact hx _
  have hn : ‖Y‖ = 1 := by
    unfold Y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  obtain ⟨a, ha, hall⟩ := h Y hy hn
  have h0 := hall 0 ⟨by linarith, by linarith⟩
  simp only [zero_smul, NormedSpace.exp_zero, mul_one] at h0
  have h1 := hall ‖X‖ ⟨by linarith, hr⟩
  unfold Y at h1
  rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul] at h1
  refine ⟨a, h0, _, h1, ?_⟩
  obtain ⟨g, _, rfl⟩ := ha
  rw [← mul_assoc, g.property.1, one_mul]

theorem OMA.partial_2 (h : isArcKakeya (matrices H) A ρ)
    (M : ℝ≥0) (hm : ∀ a ∈ A, ‖a‖ ≤ (M : ℝ)) (δ : ℝ≥0) :
    externalCoveringNumber (4 * M * δ)
      (NormedSpace.exp '' {X ∈ lieAlgebra (matrices H) | 0 < ‖X‖ ∧ ‖X‖ ≤ ρ / 2}) ≤
      (externalCoveringNumber δ A)^2 := by
  by_cases ht : externalCoveringNumber δ A = ⊤
  · simp [ht, pow_two]
  have hc := coveringNumber_two_mul_le_externalCoveringNumber δ A
  obtain ⟨C, hC, _, hcvr, he⟩ :=
    exists_set_encard_eq_coveringNumber (ne_top_of_le_ne_top ht hc)
  let f : Mat n × Mat n → Mat n := fun p => star p.1 * p.2
  have cov : IsCover (4 * M * δ)
      (NormedSpace.exp '' {X ∈ lieAlgebra (matrices H) | 0 < ‖X‖ ∧ ‖X‖ ≤ ρ / 2})
      (f '' (C ×ˢ C)) := by
    rintro _ ⟨X, ⟨hx,hp,hr⟩, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := OMA.partial_1 h X hx hp hr
    obtain ⟨c, hca, hac⟩ := hcvr ha
    obtain ⟨d, hdb, hbd⟩ := hcvr hb
    refine ⟨f (c,d), ⟨(c,d), ⟨hca,hdb⟩, rfl⟩, ?_⟩
    have aux (x y : Mat n) (he : edist x y ≤ ↑(2 * δ : ℝ≥0)) :
        ‖x - y‖ ≤ 2 * (δ : ℝ) := by
      simpa [dist_eq_norm] using (show dist x y ≤ ((2 * δ : ℝ≥0) : ℝ) from edist_le_coe.mp he)
    change edist (NormedSpace.exp X) (star c * d) ≤ _
    rw [← hab, edist_le_coe]
    change dist _ _ ≤ ((4 * M * δ : ℝ≥0) : ℝ)
    push_cast
    rw [dist_eq_norm, show star a * b - star c * d =
        star (a - c) * b + star c * (b - d) by rw [star_sub, sub_mul, mul_sub]; abel]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
    rw [norm_star, norm_star]
    calc
      _ ≤ 2 * (δ : ℝ) * M + M * (2 * (δ : ℝ)) :=
        add_le_add (mul_le_mul (aux a c hac) (hm b hb) (norm_nonneg _) (by positivity))
          (mul_le_mul (hm c (hC hca)) (aux b d hbd) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  refine cov.externalCoveringNumber_le_encard.trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_prod, he, pow_two]
  exact mul_le_mul' hc hc
