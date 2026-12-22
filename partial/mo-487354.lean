import OMAStatements.S_mo_487354
import Mathlib

-- ID: mo-487354
-- UTC: 2026-12-22T20:28:54Z
-- Source: 4416130512ce4622e0e8015c6116092a01c316ae
-- Model: GPT-6
-- This excludes the CH hypothesis of Falconer's construction.
-- A strict dimension gain for arbitrary E under the measure hypothesis is still needed.

open Set Cardinal MeasureTheory
open scoped ENNReal

theorem OMA.partial_1 : OMA.S_mo_487354.ContinuumRealValuedMeasurable →
    ℵ_ 1 < #ℝ := by
  rintro ⟨m, m0, m1, ms, ma⟩
  let : MeasurableSpace ℝ := ⊤
  have allm : ∀ s : Set ℝ, MeasurableSet s := fun _ => MeasurableSpace.measurableSet_top
  let μ : Measure ℝ := Measure.ofMeasurable (fun s _ => m s) m0
    (fun {f} _ hd => ma ℕ f (by rw [mk_nat, mk_real]; exact aleph0_lt_continuum) hd)
  have he (s : Set ℝ) : μ s = m s := Measure.ofMeasurable_apply s (allm s)
  have hu : μ univ = 1 := (he _).trans m1
  let : IsProbabilityMeasure μ := ⟨hu⟩
  let : NullSingletonClass μ := ⟨fun x => (he _).trans (ms x)⟩
  by_contra! h
  rw [mk_real] at h
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_real.trans (mk_ord_toType 𝔠).symm)
  let S (x : ℝ) := e.symm '' Iio (e x) ∪ {x}
  have hc (x : ℝ) : (S x).Countable := by
    have hi : (Iio (e x)).Countable := countable_coe_iff.mp
      (mk_le_aleph0_iff.mp (lt_aleph_one_iff.mp ((mk_Iio_toType_ord_lt (e x)).trans_le h)))
    exact (hi.image _).union (countable_singleton _)
  choose f hf using fun x => (hc x).exists_eq_range (by exact ⟨x, Or.inr rfl⟩)
  let B (n : ℕ) (y : ℝ) := {x | f x n = y}
  have hb (n : ℕ) : {y | 0 < μ (B n y)}.Countable := by
    apply Measure.countable_meas_pos_of_disjoint_iUnion (fun y => allm (B n y))
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (Eq.trans (Eq.symm hi) hj)
  have hn := (countable_iUnion hb).measure_zero μ
  have hn' : ∃ y, y ∉ ⋃ n, {y | 0 < μ (B n y)} := by
    by_contra! hall
    rw [eq_univ_of_forall hall, hu] at hn
    exact one_ne_zero hn
  obtain ⟨y, hy⟩ := hn'
  have hz : μ (⋃ n, B n y) = 0 := measure_iUnion_null fun n =>
    nonpos_iff_eq_zero.mp (not_lt.mp fun hp => hy (mem_iUnion.mpr ⟨n, hp⟩))
  have cov : S y ∪ (⋃ n, B n y) = Set.univ := by
    apply eq_univ_of_forall
    intro x
    rcases lt_trichotomy (e x) (e y) with l | q | g
    · exact Or.inl (Or.inl ⟨e x, l, e.symm_apply_apply _⟩)
    · exact Or.inl (Or.inr (e.injective q))
    · have hxy : y ∈ S x := Or.inl ⟨e y, g, e.symm_apply_apply _⟩
      rw [hf] at hxy
      exact Or.inr (mem_iUnion.mpr hxy)
  have bad := measure_union_null ((hc y).measure_zero μ) hz
  rw [cov, hu] at bad
  exact one_ne_zero bad
