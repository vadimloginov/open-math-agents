import OMAStatements.S_mo_187583
import Mathlib
-- ID: mo-187583
-- UTC: 2026-12-23T22:34:00Z
-- SHA: 6239e2220b9ca9000737920dcdb017b9848b3d40
-- Model: GPT-6
-- It remains to construct a deformation through plane fields whose boundary
-- stays foliated but may move. The radial reparametrization fixes it pointwise.
open OMA.S_mo_187583 Set
open scoped ContDiff Manifold
theorem OMA.partial_1 {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    {d : ℕ} (p : Disk d → Conormals M)
    (H : unitInterval × Disk d → Conormals M) (hc : ContinuousFamily H)
    (hi : ∀ x, H (0, x) = p x)
    (hb : ∀ t, ∀ x : Disk d, ‖x.val‖ = 1 → Foliated (H (t, x)))
    (hf : ∀ x, Foliated (H (1, x))) :
    ∃ G : unitInterval × Disk d → Conormals M, ContinuousFamily G ∧
      (∀ x, G (0, x) = p x) ∧
      (∀ t, ∀ x : Disk d, ‖x.val‖ = 1 → G (t, x) = p x) ∧
      ∀ x, Foliated (G (1, x)) := by
  have rad (x : Disk d) : ‖x.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
  let s := fun z : unitInterval × Disk d => min z.1.val (2 - 2 * ‖z.2.val‖)
  have cs : Continuous s := by unfold s; fun_prop
  have hs (z) : s z ∈ unitInterval :=
    ⟨le_min z.1.property.1 (by linarith [rad z.2]), (min_le_left _ _).trans z.1.property.2⟩
  have den (z) : 0 < 2 - s z := by linarith [(hs z).2]
  let y := fun z : unitInterval × Disk d => (2 / (2 - s z)) • z.2.val
  have yn (z) : ‖y z‖ = 2 * ‖z.2.val‖ / (2 - s z) := by
    unfold y
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by norm_num) (den z).le)]
    ring
  have hy (z) : y z ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, yn, div_le_iff₀ (den z)]
    have h : s z ≤ 2 - 2 * ‖z.2.val‖ := min_le_right _ _
    linarith
  let R : unitInterval × Disk d → unitInterval × Disk d :=
    fun z => (⟨s z,hs z⟩,⟨y z,hy z⟩)
  have cy : Continuous y := by
    unfold y
    fun_prop (disch := exact fun z => (den z).ne')
  have cr : Continuous R := (cs.subtype_mk hs).prodMk (cy.subtype_mk hy)
  have fixR (z) (hz : s z = 0) : R z = (0,z.2) := by
    apply Prod.ext
    · exact Subtype.ext hz
    · apply Subtype.ext
      change y z = z.2.val
      simp [y,hz]
  refine ⟨H ∘ R, ⟨fun z => hc.1 _, ?_⟩, ?_, ?_, ?_⟩
  · intro a k
    exact (hc.2 a k).comp ((cr.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun z hz => ⟨mem_univ _, hz.2⟩)
  · intro x
    have e : s (0,x) = 0 := min_eq_left (by change (0:ℝ) ≤ 2 - 2 * ‖x.val‖; linarith [rad x])
    exact (congrArg H (fixR _ e)).trans (hi x)
  · intro t x hx
    have e : s (t,x) = 0 := by simp [s,hx, t.property.1]
    exact (congrArg H (fixR _ e)).trans (hi x)
  · intro x
    change Foliated (H ((R (1,x)).1,(R (1,x)).2))
    rcases le_total 1 (2 - 2 * ‖x.val‖) with h|h
    · have e : (R (1,x)).1 = 1 := Subtype.ext (min_eq_left h)
      rw [e]
      exact hf _
    · apply hb
      change ‖y (1,x)‖ = 1
      rw [yn, div_eq_iff (den _).ne', show s (1,x) = _ from min_eq_right h]
      ring

