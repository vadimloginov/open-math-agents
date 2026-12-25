import OMAStatements.S_mo_70590
import Mathlib
-- ID: mo-70590
-- UTC: 2026-12-25T22:47:00Z
-- SHA: 35e571bdfc9936a8413f3f56e595c521e9705456
-- Model: GPT-6

open OMA.S_mo_70590 Filter Topology
-- Missing: produce an endpoint and an analytic determinant along the
-- metric segment, nonzero at the endpoint and detecting invertibility.
-- The compact C² estimates and the isolated-zero argument are proved below.
set_option maxHeartbeats 2000000 in
theorem OMA.partial_1 {n : ℕ} {M : Type} [TopologicalSpace M]
    (A : ClosedAtlas M n) (g h : C2Metric A) (D : ℝ → ℝ)
    (hd : AnalyticOnNhd ℝ D (Set.Icc 0 1)) (h1 : D 1 ≠ 0)
    (reg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, D t ≠ 0 →
      ∃ m : C2Metric A, HasTrivialKernel A m ∧
        ∀ a x i j, m.g a x i j - g.g a x i j = t * (h.g a x i j - g.g a x i j))
    (ε : ℝ) (he : 0 < ε) :
    ∃ m : C2Metric A, C2Close A m g ε ∧ HasTrivialKernel A m := by
  let E := EuclideanSpace ℝ (Fin n)
  have dn : ∀ᶠ t in 𝓝[≠] (0 : ℝ), D t ≠ 0 := by
    by_contra! hf
    exact h1 (hd.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Icc
      (Set.left_mem_Icc.mpr zero_le_one) hf (Set.right_mem_Icc.mpr zero_le_one))
  have scale (t : ℝ) (i : Fin n) (f : E → ℝ) :
      partialDir i (fun x => t * f x) = fun x => t * partialDir i f x := by
    funext x
    change fderiv ℝ (t • f) x _ = _
    rw [fderiv_const_smul_field]
    rfl
  let u := fun a (i j : Fin n) (x : E) => h.g a x i j - g.g a x i j
  let K := fun a => A.charts a '' A.compactSet a
  have est : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ a i j, ∀ x ∈ K a,
      |t * u a i j x| < ε ∧
      (∀ p, |t * partialDir p (u a i j) x| < ε) ∧
      (∀ p q, |t * partialDir p (partialDir q (u a i j)) x| < ε) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have kc : IsCompact (K a) := (A.compactSet_compact a).image_of_continuousOn
      ((A.charts a).continuousOn.mono (A.compactSet_sub a))
    have ks : K a ⊆ (A.charts a).target := by
      rintro _ ⟨x,hx,rfl⟩
      exact (A.charts a).map_source (A.compactSet_sub a hx)
    have bound (f : E → ℝ) (hf : ContinuousOn f (A.charts a).target) :
        ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K a, |t * f x| < ε := by
      obtain ⟨C,hC⟩ := kc.exists_bound_of_continuousOn (hf.mono ks)
      have small : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * C < ε :=
        (continuousAt_id.abs.mul continuousAt_const).eventually
          (gt_mem_nhds (by simpa using he : |id (0 : ℝ)| * C < ε))
      filter_upwards [small] with t ht x hx
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by simpa using hC x hx) (abs_nonneg t)) ht
    have hu : ContDiffOn ℝ 2 (u a i j) (A.charts a).target :=
      (h.c2 a i j).sub (g.c2 a i j)
    have du (p : Fin n) : ContDiffOn ℝ 1 (partialDir p (u a i j)) (A.charts a).target :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) (A.charts a).open_target).mp
        hu).2.2.clm_apply contDiffOn_const
    have ddu (p q : Fin n) : ContDiffOn ℝ 0 (partialDir p (partialDir q (u a i j))) (A.charts a).target :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (A.charts a).open_target).mp
        (du q)).2.2.clm_apply contDiffOn_const
    filter_upwards [bound _ hu.continuousOn,
      eventually_all.mpr (fun p => bound _ (du p).continuousOn),
      eventually_all.mpr (fun p => eventually_all.mpr (fun q => bound _ (ddu p q).continuousOn))]
      with t h0 h2 h3 x hx
    exact ⟨h0 x hx, fun p => h2 p x hx, fun p q => h3 p q x hx⟩
  have hi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, hD, hest⟩ := (hi.and
    ((dn.filter_mono (nhdsGT_le_nhdsNE _)).and (est.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨m, hm, eq⟩ := reg t ht hD
  refine ⟨m, ?_, hm⟩
  intro a x hx i j
  simp only [eq, scale]
  exact hest a i j x hx

#print axioms OMA.partial_1
