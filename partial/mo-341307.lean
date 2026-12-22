import OMAStatements.S_mo_341307
import Mathlib

-- ID: mo-341307
-- UTC: 2026-12-22T10:48:18Z
-- SHA: 8a414794c4e36d88c0b8ef2c2b8d77b4e6289692
-- Model: GPT-6
-- Reduction to positive codimension at most n and a germ through the origin.
-- Finite generation for these germs, including singular ones, remains open here.
open OMA.S_mo_341307 MeasureTheory Metric Topology Filter
open scoped ENNReal NNReal

theorem OMA.partial_1 {n c : ℕ} {U Y : Set (Fin n → ℂ)}
    (h0 : 0 ∈ U) (ha : IsAnalyticSubset U Y) (hp : IsPureCodim U Y c)
    (ht : asymptoticLCT U Y c = 1) : 0 ∈ Y ∧ 0 < c ∧ c ≤ n := by
  obtain ⟨W, hw, hw0, wu, k, f, hf, he⟩ := ha.2 0 h0
  have forbid (h : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), z ∈ Y → c = 0) : False := by
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (hw.mem_nhds hw0) h)
    have bound : (2 : ℝ≥0∞) ≤ lctAtOrigin U Y (c * 1) := by
      unfold lctAtOrigin
      refine le_iSup_of_le (2 : ℝ≥0) (le_iSup_of_le ?_ (by norm_num))
      refine ⟨ball 0 r, isOpen_ball, mem_ball_self hr, fun z hz => wu (hs hz).1,
        1, fun _ _ => 1, fun j => ⟨analyticOnNhd_const, ?_⟩, ?_⟩
      · intro y hy i hi
        have hc : c = 0 := (hs hy.2).2 hy.1
        simp [hc] at hi
      · simpa using (measure_ball_lt_top (μ := volume) (x := (0 : Fin n → ℂ)) (r := r))
    have b : (1 : ℕ) * lctAtOrigin U Y (c * 1) ≤ asymptoticLCT U Y c := by
      unfold asymptoticLCT
      exact le_iSup_of_le 1 (le_iSup_of_le le_rfl le_rfl)
    rw [ht] at b
    simp only [Nat.cast_one, one_mul] at b
    exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1) (bound.trans b)
  have hy : 0 ∈ Y := by
    by_contra hn
    have neg : ¬ ∀ j, f j 0 = 0 := fun h => hn ((he.symm ▸ (show (0 : Fin n → ℂ) ∈
      {z ∈ W | ∀ j, f j z = 0} from ⟨hw0, h⟩) : (0 : Fin n → ℂ) ∈ Y ∩ W).1)
    obtain ⟨j, hj⟩ := not_forall.mp neg
    apply forbid
    filter_upwards [hw.mem_nhds hw0, (hf j 0 hw0).continuousAt.eventually_ne hj] with z hz hne
    intro zy
    have hzw : z ∈ Y ∩ W := ⟨zy, hz⟩
    rw [he] at hzw
    exact (hne (hzw.2 j)).elim
  refine ⟨hy, Nat.pos_of_ne_zero (fun e => forbid (Eventually.of_forall fun _ _ => e)), ?_⟩
  obtain ⟨y, _, _, _, _, _, g, _, _, hg⟩ := Set.nonempty_of_mem (hp hy) |>.of_closure
  simpa using LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℂ g y).toLinearMap) hg
