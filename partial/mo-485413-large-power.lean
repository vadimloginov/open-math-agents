import OMAStatements.S_mo_485413_large_power
import Mathlib

-- ID: mo-485413-large-power
-- UTC: 2026-12-25T20:36:32Z
-- SHA: 9209b51b999a138ee082a18eba170516d1757a1e
-- Model: GPT-6
-- It remains to show that the exceptional probability on the right tends
-- to zero with dimension. The scaling factor may depend on the sample.

open OMA.S_mo_485413_large_power MeasureTheory Filter Topology
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem OMA.partial_1 (d : ℕ) :
    limsup (failProb d) atTop ≤ law d {v | ¬ ∃ (r : ℝ) (B : Matrix (Fin d) (Fin d) ℝ),
      0 < r ∧ r < 1 ∧ 0 < B.trace ∧
      ∀ i j, Tendsto (fun s : ℕ => (matA v ^ s) i j / r ^ s) atTop (𝓝 (B i j))} := by
  classical
  have hf : IsFiniteMeasure (uniformSphere d) := by
    constructor
    unfold uniformSphere
    rw [Measure.smul_apply, smul_eq_mul]
    exact lt_of_le_of_lt (ENNReal.inv_mul_le_one _) ENNReal.one_lt_top
  have hl : IsFiniteMeasure (law d) := by unfold law; infer_instance
  have hc : Continuous (matA (d := d)) := by
    unfold matA
    simp only [List.ofFn_eq_map, ← List.map_reverse]
    generalize (List.finRange d).reverse = l
    induction l with
    | nil => simp; exact continuous_const
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      refine Continuous.mul ?_ ih
      unfold proj Matrix.vecMulVec
      fun_prop
  let E := fun s : ℕ => {v : Fin d → UnitSphere d |
    Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2}
  have me (s) : MeasurableSet (E s) := by
    apply IsOpen.measurableSet
    apply isOpen_lt <;> fun_prop
  let T := fun n : ℕ => ⋃ s ≥ n, E s
  have hm : Antitone T := by
    intro n m h v hv
    simp only [T, Set.mem_iUnion] at *
    obtain ⟨s, hs, hv⟩ := hv
    exact ⟨s, h.trans hs, hv⟩
  have ht := tendsto_measure_iInter_atTop (μ := law d) (s := T)
    (fun n => (MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => me s).nullMeasurableSet)
    hm ⟨0, measure_ne_top _ _⟩
  refine le_trans (b := law d (⋂ n, T n)) ?_ (measure_mono ?_)
  · rw [← ht.limsup_eq]
    refine limsup_le_limsup ?_
    exact Eventually.of_forall fun s => measure_mono
      (Set.subset_iUnion₂_of_subset s le_rfl (Set.Subset.refl (E s)))
  intro v hv
  rintro ⟨r, B, hr, hr1, hb, h⟩
  have tr := tendsto_finsetSum Finset.univ fun i _ => h i i
  have sq := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (h i j).pow 2
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1).mul sq
  rw [zero_mul] at z
  obtain ⟨n, hn⟩ := eventually_atTop.1 (z.eventually_lt tr hb)
  have hvn := Set.mem_iInter.mp hv n
  simp only [T, Set.mem_iUnion] at hvn
  obtain ⟨s, hs, he⟩ := hvn
  have hh := mul_lt_mul_of_pos_left (hn s hs) (pow_pos hr s)
  change Matrix.trace (matA v ^ s) < ∑ i, ∑ j, (matA v ^ s) i j ^ 2 at he
  apply he.not_ge
  apply le_of_lt
  simp only [Finset.mul_sum] at hh
  have h1 (a : ℝ) : r ^ s * (r ^ s * (a / r ^ s) ^ 2) = a ^ 2 := by field_simp
  have h2 (a : ℝ) : r ^ s * (a / r ^ s) = a := by field_simp
  simp only [h1, h2] at hh
  exact hh

