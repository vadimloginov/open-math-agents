import OMAStatements.S_mo_199378
import Mathlib
-- ID: mo-199378
-- UTC: 2026-12-26T12:32:25Z
-- SHA: 559faecd7990b6f3490579dc1d8fac0fbe34441d
-- Model: GPT-6
-- It remains to prove the power saving for the raw count of bad discriminants.
open OMA.S_mo_199378 Filter Asymptotics

theorem OMA.partial_1 (d : ℕ) {X : ℝ} (hx : 1 ≤ X) :
    X ^ (∑ i : Fin (d-1), (i.val + 2)) ≤ ((box d X).card : ℝ) := by
  unfold box
  rw [Fintype.card_piFinset, Nat.cast_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  · intro i _
    exact pow_nonneg (by linarith) _
  intro i _
  rw [Int.card_Icc]
  generalize he : X ^ (i.val + 2) = y
  have hy : 0 ≤ y := he ▸ pow_nonneg (by linarith : 0 ≤ X) (i.val + 2)
  have hf := Int.floor_nonneg.mpr hy
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.lt_floor_add_one y, show (0:ℝ) ≤ ⌊y⌋ by exact_mod_cast hf]

theorem OMA.partial_2 (d : ℕ) (δ c : ℝ)
    (h : (fun X : ℝ => ((bad d δ X).card : ℝ)) =O[atTop]
      (fun X : ℝ => X ^ (∑ i : Fin (d-1), (i.val + 2)) * X ^ (-c))) :
    (fun X : ℝ => ((bad d δ X).card : ℝ) / ((box d X).card : ℝ)) =O[atTop]
      (fun X : ℝ => X ^ (-c)) := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  apply IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1:ℝ), hb.bound] with X hx hX
  have hp : 0 < X := by linarith
  have hl := OMA.partial_1 d hx
  have hd : 0 < ((box d X).card : ℝ) := lt_of_lt_of_le (by positivity) hl
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ (bad d δ X).card),
    abs_div, abs_of_pos hd, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp (-c)),
    abs_of_pos (pow_pos hp _)] at hX ⊢
  apply (div_le_iff₀ hd).mpr
  exact hX.trans (by rw [← mul_assoc, mul_right_comm]; gcongr)
#print axioms OMA.partial_1
#print axioms OMA.partial_2

