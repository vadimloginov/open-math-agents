import OMAStatements.S_mo_479897
import Mathlib
-- ID: mo-479897
-- UTC: 2026-12-22T13:37:35Z
-- SHA: 6395d5eec315affff4dbfb671ca9bb8656e26916
-- Model: GPT-6

open GromovHausdorff Metric Set

-- Missing geometric estimate: deduce short boundary from small diameters
-- of all distance spheres about a common point, using curvature and convexity.
theorem OMA.partial_1 (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (L : ℝ) (hL : 0 < L) [Nonempty (Icc (0 : ℝ) L)]
    {r : ℝ} (h : ghDist X (Icc (0 : ℝ) L) < r) :
    ∃ p : X, ∀ x y : X, dist p x = dist p y → dist x y < 6 * r := by
  obtain ⟨f, g, hf, hg, he⟩ := ghDist_eq_hausdorffDist X (Icc (0 : ℝ) L)
  rw [he] at h
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (range_nonempty f) (range_nonempty g) (isCompact_range hf.continuous).isBounded
    (isCompact_range hg.continuous).isBounded
  let z : Icc (0 : ℝ) L := ⟨0, le_rfl, hL.le⟩
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_dist_lt_of_hausdorffDist_lt' (show g z ∈ range g from ⟨z, rfl⟩) h fin
  have aux (x : X) : ∃ t : Icc (0 : ℝ) L, dist (f x) (g t) < r ∧
      dist p x < t.val + 2*r ∧ t.val < dist p x + 2*r := by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := exists_dist_lt_of_hausdorffDist_lt (show f x ∈ range f from ⟨x, rfl⟩) h fin
    refine ⟨t, ht, ?_⟩
    have a := dist_triangle4 (f p) (g z) (g t) (f x)
    have b := dist_triangle4 (g z) (f p) (f x) (g t)
    have e : dist (g z) (g t) = t.val := by
      rw [hg.dist_eq, dist_comm, Subtype.dist_eq, Real.dist_eq]
      change |t.val - 0| = t.val
      rw [sub_zero, abs_of_nonneg t.property.1]
    rw [e, hf.dist_eq, dist_comm (g t)] at a
    rw [e, hf.dist_eq, dist_comm (g z)] at b
    constructor <;> linarith
  refine ⟨p, ?_⟩
  intro x y heq
  obtain ⟨u, hu, a, b⟩ := aux x
  obtain ⟨v, hv, c, d⟩ := aux y
  have w := dist_triangle4 (f x) (g u) (g v) (f y)
  rw [hf.dist_eq, hg.dist_eq, Subtype.dist_eq, Real.dist_eq, dist_comm (g v)] at w
  have e : |u.val - v.val| < 4*r := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith
