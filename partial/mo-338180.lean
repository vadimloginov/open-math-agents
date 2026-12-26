import OMAStatements.S_mo_338180
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

-- ID: mo-338180
-- UTC: 2026-12-26T02:14:54Z
-- SHA: cd4476e06abe2d40772036019a0513e6e0d4b63c
-- Model: GPT-6

open OMA.S_mo_338180 Real Filter GromovHausdorff
open scoped ContDiff Manifold Topology

-- Integer rescaling decreases the comparison angle, including degenerate triangles.
set_option maxHeartbeats 1500000 in
theorem OMA.partial_1 {M : Type*} (d : MetricSpace M) (h : HasLowerBound d 1)
    (n : ℕ) (hn : 0 < (n : ℝ)) : HasLowerBound d n := by
  let := d
  have ratio (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (k : ℕ) :
      sinh (k * u) * sinh v ≤ sinh u * sinh (k * v) := by
    have hv := hu.trans huv
    have mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : cosh a ≤ cosh b := by
      rw [cosh_le_cosh, abs_of_nonneg ha, abs_of_nonneg (ha.trans hab)]
      exact hab
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, sinh_add, sinh_add]
      have m := mono (mul_nonneg (Nat.cast_nonneg k) hu)
        (mul_le_mul_of_nonneg_left huv (Nat.cast_nonneg k))
      have a := mul_le_mul ih (mono hu huv) (cosh_pos u).le
        (mul_nonneg (sinh_nonneg_iff.mpr hu) (sinh_nonneg_iff.mpr (by positivity)))
      have b := mul_le_mul_of_nonneg_right m
        (mul_nonneg (sinh_nonneg_iff.mpr hu) (sinh_nonneg_iff.mpr hv))
      linarith only [a,b]
  have angle (p x y : M) (hx : p ≠ x) (hy : p ≠ y) :
      comparisonAngle d n p x y ≤ comparisonAngle d 1 p x y := by
    let a := dist p x
    let b := dist p y
    let c := dist x y
    let u := (c + a - b) / 2
    let v := (c + b - a) / 2
    have ha : 0 < a := dist_pos.mpr hx
    have hb : 0 < b := dist_pos.mpr hy
    have t : c ≤ a + b := dist_triangle_left x y p
    have hu : 0 ≤ u := by unfold u c a b; linarith [dist_triangle p x y]
    have hv : 0 ≤ v := by
      unfold v c a b
      linarith [dist_triangle p y x, dist_comm x y]
    have formula (r : ℝ) (hr : 0 < r) :
        (cosh (r*a) * cosh (r*b) - cosh (r*c)) / (sinh (r*a) * sinh (r*b)) =
        1 - 2 * (sinh (r*u) / sinh (r*a)) * (sinh (r*v) / sinh (r*b)) := by
      have e : cosh (r*c) = cosh (r*a) * cosh (r*b) - sinh (r*a) * sinh (r*b)
          + 2 * sinh (r*u) * sinh (r*v) := by
        rw [← cosh_sub, show r*a-r*b = r*u-r*v by unfold u v; ring,
          show r*c = r*u+r*v by unfold u v; ring, cosh_add, cosh_sub]
        ring
      rw [e]
      have h₁ := sinh_pos_iff.mpr (mul_pos hr ha)
      have h₂ := sinh_pos_iff.mpr (mul_pos hr hb)
      field_simp
      ring
    apply arccos_le_arccos
    rw [formula 1 one_pos, formula n hn]
    simp only [one_mul]
    have bound (s w : ℝ) (hs : 0 ≤ s) (hw : 0 < w) (hsw : s ≤ w) :
        sinh (n*s) / sinh (n*w) ≤ sinh s / sinh w :=
      (div_le_div_iff₀ (sinh_pos_iff.mpr (mul_pos hn hw)) (sinh_pos_iff.mpr hw)).mpr
        (ratio s w hs hsw n)
    exact sub_le_sub_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (bound u a hu ha (by unfold u; linarith)) (by norm_num))
      (bound v b hv hb (by unfold v; linarith)) (by positivity) (by positivity)) _
  refine ⟨h.1, fun p x y z hx hy hz => ?_⟩
  exact le_trans (add_le_add (add_le_add (angle p x y hx hy) (angle p y z hy hz))
    (angle p z x hz hx)) (h.2 p x y z hx hy hz)

-- The remaining geometric step is to construct a common smooth atlas and
-- arbitrarily accurate smooth distance approximations with curvature ≥ -1.
universe u
theorem OMA.partial_2
    (approx : ∀ (M : Type u) [d : MetricSpace M] [Nonempty M] [CompactSpace M]
        [ChartedSpace Plane M], HasLowerBound d 1 →
      ∃ atlas : ChartedSpace Plane M,
        letI := atlas
        ∃ smooth : IsManifold (𝓘(ℝ, Plane)) ∞ M,
          letI := smooth
          ∀ ε : ℝ, 0 < ε → ∃ g : MetricSpace M,
            g.toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace ∧
            @IsSmoothDistance M d.toUniformSpace.toTopologicalSpace atlas smooth g ∧ HasLowerBound g 1 ∧
            ∀ x y, |g.dist x y - d.dist x y| ≤ ε) :
    type_of% @OMA.S_mo_338180.main.{u} := by
  intro M d hne hc charts h
  obtain ⟨atlas, smooth, H⟩ := approx M h
  let := atlas
  let := smooth
  obtain ⟨e, _, he, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose g hg using fun i => H (e i) (he i)
  have comp (i : ℕ) : @CompactSpace M (g i).toUniformSpace.toTopologicalSpace := by
    rw [(hg i).1]
    exact hc
  refine ⟨atlas, smooth, g, comp, fun i => ⟨(hg i).1, (hg i).2.1, ?_⟩, ?_⟩
  · simpa using OMA.partial_1 (g i) (hg i).2.2.1 10 (by norm_num)
  · have upper (i : ℕ) : @ghDist M M (g i) hne (comp i) d hne hc ≤ e i / 2 := by
      have hh := @ghDist_le_of_approx_subsets M (g i) (comp i) hne M d hc hne
        Set.univ (fun z => z.val) 0 (e i) 0
        (fun x => ⟨x, Set.mem_univ _, le_of_eq (@dist_self M (g i).toPseudoMetricSpace x)⟩)
        (fun x => ⟨⟨x, Set.mem_univ _⟩, le_of_eq (dist_self x)⟩)
        (fun x y => (hg i).2.2.2 x y)
      simpa only [zero_add, add_zero] using hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using lim.div_const 2) (fun i => by unfold ghDist; exact dist_nonneg) upper
