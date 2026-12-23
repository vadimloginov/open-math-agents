import OMAStatements.S_mo_245276
import Mathlib
-- ID: mo-245276
-- UTC: 2026-12-23T00:12:23Z
-- SHA: d4086eba1145bad88f8c71fd6345449f1e0d9d68
-- Main: 8c48b8970be7d1d7dcff56270d6ddd99d7d1b04f
-- Model: GPT-6
-- A matching asymptotic for the weighted regulators remains to be proved.
open OMA.S_mo_245276

theorem OMA.partial_1 (D : ℕ) (h : IsQuadDisc D) :
    (1 + Real.sqrt D) / 2 ≤ eps D := by
  obtain ⟨a, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (d := (D : ℤ)) (by exact_mod_cast h.1) (mt Int.isSquare_natCast_iff.mp h.2.2)
  apply le_csInf
  · refine ⟨_, (2*a.x).toNat, (2*a.y).toNat, by omega, by omega, Or.inl ?_, rfl⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 2*a.x), Int.toNat_of_nonneg (by omega : 0 ≤ 2*a.y)]
    linear_combination 4 * a.prop
  · rintro t ⟨u,v,hu,hv,_,rfl⟩
    have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
    have hv' : (1 : ℝ) ≤ v := by exact_mod_cast hv
    gcongr
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hv'

open scoped Classical in
theorem OMA.partial_2 (x : ℕ) :
    (∑ D ∈ (Finset.Ico 1 x).filter IsQuadDisc,
      (h2 D : ℝ) * Real.log ((1 + Real.sqrt D) / 2)) ≤ weightedH2Sum x := by
  apply Finset.sum_le_sum
  intro D hD
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (OMA.partial_1 D (Finset.mem_filter.mp hD).2)) (Nat.cast_nonneg _)
