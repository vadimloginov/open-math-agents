import OMAStatements.S_mo_348290
import Mathlib
-- ID: mo-348290
-- UTC: 2026-12-23T03:53:11Z
-- Upstream main: edff137120faf4c59857c249b25ed677b3b4286d
-- SHA: 417899e00084dcb58d6c3d0072a20bbdc5b5e7c2
-- Model: GPT-6

open OMA.S_mo_348290 MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

-- It remains to derive a uniform packing bound for the boundary slice
-- from local triangle comparison, with B strictly below C * ε^(n-1).
theorem OMA.partial_1 {M : Type} (m : MetricSpace M) (S : Set M)
    (k : ℕ) (B : ℝ≥0∞)
    (pack : ∀ δ : ℝ≥0, 0 < δ → ∃ r : ℝ≥0, 0 < r ∧ r ≤ δ ∧
      ∃ N : ℕ, @Metric.packingNumber M m.toPseudoEMetricSpace r S ≤ N ∧
        (N : ℝ≥0∞) * (2 * (r : ℝ≥0∞)) ^ k ≤ B) :
    hausdorffVol m (k : ℝ) S ≤ B := by
  classical
  let : MetricSpace M := m
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨δ, -, hδ, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose r hr hd N hn hb using fun i => pack (δ i) (hδ i)
  have htop (i : ℕ) : packingNumber (r i) S ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hn i) (by simp))
  let A (i : ℕ) := maximalSeparatedSet (r i) S
  have bound (i : ℕ) : (A i).encard ≤ N i :=
    (encard_maximalSeparatedSet (htop i)).trans_le (hn i)
  have fin (i : ℕ) : (A i).Finite :=
    Set.encard_lt_top_iff.mp ((bound i).trans_lt (by simp))
  let (i : ℕ) : Fintype (A i) := (fin i).fintype
  let T (i : ℕ) (x : A i) := closedEBall x.val (r i)
  have lim : Tendsto (fun i => (2 : ℝ≥0∞) * r i) atTop (𝓝 0) := by
    have hl := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => (hr i).le) hd
    simpa using ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (ENNReal.tendsto_coe.mpr hl) (by simp)
  refine (Measure.hausdorffMeasure_le_liminf_sum (k : ℝ) S _ lim T
    (Eventually.of_forall fun i x => Metric.ediam_closedEBall_le) ?_).trans ?_
  · apply Eventually.of_forall
    intro i x hx
    obtain ⟨y,hy,hxy⟩ := isCover_maximalSeparatedSet (htop i) hx
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  · refine liminf_le_of_le (h := ?_)
    intro b h
    obtain ⟨i,hi⟩ := h.exists
    have hc : Fintype.card (A i) ≤ N i := by
      have h := bound i
      rw [← Set.coe_fintypeCard] at h
      exact_mod_cast h
    refine hi.trans (le_trans (Finset.sum_le_sum (g := fun _ => (2 * (r i : ℝ≥0∞)) ^ k)
      (fun x _ => ?_)) ?_)
    · rw [ENNReal.rpow_natCast]
      exact pow_le_pow_left' Metric.ediam_closedEBall_le _
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact (mul_le_mul_left (show (Fintype.card (A i) : ℝ≥0∞) ≤ N i by exact_mod_cast hc) _).trans (hb i)
