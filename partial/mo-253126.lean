import OMAStatements.S_mo_253126

-- ID: mo-253126
-- UTC: 2026-12-25T22:58:18Z
-- SHA: 29c8e871be4ab6609e56fea49b0e1ca0599b088f
-- Model: GPT-6
-- Local radial contraction is necessary. A disproof still needs a closed
-- aspherical example with hyperbolic fundamental group violating this
-- condition for every smooth metric.
open Bundle Manifold OMA.S_mo_253126
open scoped Bundle ContDiff Manifold Topology

theorem OMA.partial_1 {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]
    (h : HasNonPositiveSectionalCurvature n M) :
    ∃ rb : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x),
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := rb
    IsContMDiffRiemannianBundle (𝓡 n) ∞ (E n) (fun x : M => TangentSpace (𝓡 n) x) ∧
    IsContinuousRiemannianBundle (E n) (fun x : M => TangentSpace (𝓡 n) x) ∧
    ∀ o : M, ∃ U ∈ 𝓝 o, ∀ x y z u v : M,
      x ∈ U → y ∈ U → z ∈ U → u ∈ U → v ∈ U →
      let d := fun a b : M => (riemannianEDist (𝓡 n) a b).toReal
      ∀ t : ℝ, 0 ≤ t → 0 < d x y → 0 < d x z →
      d x u + d u y = d x y → d x v + d v z = d x z →
      d x u = t * d x y → d x v = t * d x z →
      d u v ≤ t * d y z := by
  obtain ⟨rb, hs, hc, cat⟩ := h
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := rb
  refine ⟨rb, hs, hc, ?_⟩
  intro o
  obtain ⟨U, ho, H⟩ := cat o
  refine ⟨U, ho, ?_⟩
  intro x y z u v hx hy hz hu hv d t ht hxy hxz h1 h2 h3 h4
  have sym (a b : M) : d a b = d b a := by
    unfold d
    rw [riemannianEDist_comm]
  have A := H y x z v hy hx hz hv h2 hxz
  have B := H v x y u hv hx hy hu h1 hxy
  change d y v ^ 2 ≤ (1 - d x v / d x z) * d y x ^ 2 + d x v / d x z * d y z ^ 2 -
    d x v / d x z * (1 - d x v / d x z) * d x z ^ 2 at A
  change d v u ^ 2 ≤ (1 - d x u / d x y) * d v x ^ 2 + d x u / d x y * d v y ^ 2 -
    d x u / d x y * (1 - d x u / d x y) * d x y ^ 2 at B
  rw [h4, mul_div_cancel_right₀ _ hxz.ne', sym y x] at A
  rw [h3, mul_div_cancel_right₀ _ hxy.ne', sym v x, h4, sym v y, sym v u] at B
  have C : d u v ^ 2 ≤ (t * d y z) ^ 2 := by
    linarith only [B, mul_le_mul_of_nonneg_left A ht]
  exact le_of_sq_le_sq C (mul_nonneg ht ENNReal.toReal_nonneg)

#print axioms OMA.partial_1
