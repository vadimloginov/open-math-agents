import OMAStatements.S_sparse_crystal_random_supports_locally_stable_up_to_half
import Mathlib
-- ID: sparse-crystal-random-supports-locally-stable-up-to-half
-- UTC: 2026-12-24T10:42:48Z
-- SHA: c4760a7f40a275feaf7178d2c4e4a275e48e526f
-- Model: GPT-6
open OMA.S_sparse_crystal_random_supports_locally_stable_up_to_half
-- Remaining step: bound the proportion of supports failing the finite tests.
theorem OMA.partial_1 {n : ℕ} {T : Finset (Grid n)} (ha : anchor T) : certificate T := by
  obtain ⟨a, ha, hr⟩ := ha
  refine ⟨fun j => if j = a then 1 else 0, fun j hj => if_neg (by rintro rfl; contradiction), ?_⟩
  intro i hi
  refine ⟨fun v => if v = i - a then 1 else 0, if a + a - i = i then 2 else 1, by split <;> decide, ?_⟩
  intro j hj
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h₁ : j - (i - a) = a ↔ i = j := by constructor <;> intro h <;> linear_combination -h
  have h₂ : j + (i - a) = a ↔ a + a - i = j := by constructor <;> intro h <;> linear_combination -h
  simp only [h₁, h₂]
  by_cases e : i = j
  · subst j; simp only [if_true]; split_ifs <;> norm_num
  · have ne : a + a - i ≠ j := fun h => e ((hr i hi (h.symm ▸ hj)).symm.trans h)
    simp [e, ne]

theorem OMA.partial_2 {n : ℕ} {T : Finset (Grid n)} (hc : certificate T) : nonsingular T := by
  obtain ⟨x, hx, hw⟩ := hc
  let y : Grid n → ℝ := fun i => x i
  refine ⟨y, fun i hi => by simp [y, hx i hi], ?_⟩
  intro h hh hz
  have D := hasFDerivAt_pi.mpr (fun v : Grid n =>
    HasFDerivAt.fun_sum (u := Finset.univ) (fun (i : Grid n) _ =>
      (hasFDerivAt_apply (𝕜 := ℝ) i y).mul (hasFDerivAt_apply (𝕜 := ℝ) (i-v) y)))
  unfold autocorr at hz
  erw [D.fderiv] at hz
  have row (v : Grid n) : ∑ j, (y (j-v) + y (j+v)) * h j = 0 := by
    have H := congrFun hz v
    simp [Finset.sum_add_distrib] at H
    simp only [add_mul, Finset.sum_add_distrib]
    rw [add_comm, ← Equiv.sum_comp (Equiv.addRight v) (fun i => y i * h (i-v))] at H
    simpa [add_comm] using H
  funext i
  by_cases hi : i ∈ T
  · obtain ⟨w,c,hn,he⟩ := hw i hi
    apply (mul_eq_zero.mp (show (c:ℝ) * h i = 0 from ?_)).resolve_left (by exact_mod_cast hn)
    calc
      _ = ∑ j, (if i = j then (c:ℝ) else 0) * h j := by simp [ite_mul]
      _ = ∑ j, (∑ v, (w v:ℝ) * (y (j-v) + y (j+v))) * h j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ T
        · congr 1
          simpa [y] using congrArg (Int.cast : ℤ → ℝ) (he j hj).symm
        · simp [hh j hj]
      _ = 0 := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, row, mul_zero, Finset.sum_const_zero]
  · exact hh i hi

open Filter
theorem OMA.partial_3 (t : ℕ → ℕ) (ht : ∀ N ≥ 2, 1 ≤ t N ∧ t N ≤ N / 2 + 1)
    (hf : Tendsto (fun n => (failures n (t (n+2)) : ℝ) / Nat.choose (n+2) (t (n+2)))
      atTop (nhds 0)) :
    Tendsto (fun n => probability n (t (n+2))) atTop (nhds 1) := by
  classical
  have bounds (n : ℕ) :
      1 - (failures n (t (n+2)) : ℝ) / Nat.choose (n+2) (t (n+2)) ≤ probability n (t (n+2)) ∧
      probability n (t (n+2)) ≤ 1 := by
    let k := t (n+2)
    have hk := ht (n+2) (by omega)
    have hp : (0:ℝ) < Nat.choose (n+2) k := by
      exact_mod_cast Nat.choose_pos (show k ≤ n+2 by unfold k; omega)
    have card : (family n k).card = Nat.choose (n+2) k := by
      simp [family, Grid, ZMod.card]
    have low : Nat.choose (n+2) k ≤ goodCount n k + failures n k := by
      rw [← card, ← Finset.card_filter_add_card_filter_not (s := family n k) nonsingular]
      apply Nat.add_le_add_left
      apply Finset.card_le_card
      intro T h
      obtain ⟨hm,hn⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm, fun ha => hn (OMA.partial_2 (OMA.partial_1 ha)),
        fun hc => hn (OMA.partial_2 hc)⟩
    have up : goodCount n k ≤ Nat.choose (n+2) k := by
      rw [← card]; exact Finset.card_filter_le _ _
    unfold probability
    constructor
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp, one_mul]
      exact_mod_cast low
    · rw [div_le_iff₀ hp, one_mul]; exact_mod_cast up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hf)
    tendsto_const_nhds (fun n => (bounds n).1) (fun n => (bounds n).2)
