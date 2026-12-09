import OMAStatements.S_mo_225395
import Mathlib

-- Problem: mo-225395
-- Upstream: https://mathoverflow.net/questions/225395
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux225395

open Finset

theorem sum3 (a n : ℕ) (A B C : ℝ) :
    ∑ j ∈ range (a + n + 1), (if j < a then A else if j = a + n then B else C)
      = a * A + n * C + B := by
  rw [sum_range_succ, sum_range_add]
  have h1 : ∑ x ∈ range a, (if x < a then A else if x = a + n then B else C)
      = ∑ x ∈ range a, A := by
    refine sum_congr rfl fun x hx => ?_
    rw [if_pos (mem_range.mp hx)]
  have h2 : ∑ x ∈ range n, (if a + x < a then A else if a + x = a + n then B else C)
      = ∑ x ∈ range n, C := by
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    rw [if_neg (by omega), if_neg (by omega)]
  rw [h1, h2, if_neg (by omega), if_pos rfl]
  simp

theorem key (ε : ℝ) (hε : ε < 1 / 2) (a n : ℕ) (ha : 2 ≤ a) (hn : 1 ≤ n) (m : ℕ)
    (hm : m = a + n + 1) :
    ∃ T : Matrix (Fin m) (Fin m) ℝ,
        T.transpose * T = 1 ∧
        (∀ i j : Fin m, i ≤ j → T i j ≠ 0) ∧
        (∀ i : Fin m, a ≤ i.val →
          ε ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val), T i j ^ 2) ∧
        (∃ i : Fin m, a ≤ i.val ∧
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => a ≤ j.val), T i j ^ 2 ≤ 1 - ε) ∧
        (∀ i i' : Fin m, i.val < a → a ≤ i'.val →
          (∃ j : Fin m, a ≤ j.val ∧ T i j ≠ T i' j) ∧
          (∃ j : Fin m, a ≤ j.val ∧ T i j ≠ -T i' j)) := by
  subst hm
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨p, hp, hp2⟩ : ∃ p : ℝ, 0 < p ∧ p * p = 1 / (2 * a) :=
    ⟨Real.sqrt (1 / (2 * a)), Real.sqrt_pos.mpr (by positivity),
      Real.mul_self_sqrt (by positivity)⟩
  obtain ⟨c, hc, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c * c = 1 / (4 * n) :=
    ⟨Real.sqrt (1 / (4 * n)), Real.sqrt_pos.mpr (by positivity),
      Real.mul_self_sqrt (by positivity)⟩
  have hp3 : p * p < 1 / 2 := by
    rw [hp2]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hc3 : c * c ≤ 1 / 4 := by
    rw [hc2]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hap : (a : ℝ) * (p * p) = 1 / 2 := by rw [hp2]; field_simp
  have hnc : (n : ℝ) * (c * c) = 1 / 4 := by rw [hc2]; field_simp
  let v : ℕ → ℝ := fun j => if j < a then p else if j = a + n then 1 / 2 else c
  have hv : ∀ j, v j = if j < a then p else if j = a + n then 1 / 2 else c := fun j => rfl
  have hvpos : ∀ j, 0 < v j := by
    intro j; rw [hv]; split_ifs <;> first | assumption | linarith
  have hvsq : ∀ j, v j * v j < 1 / 2 := by
    intro j; rw [hv]; split_ifs <;> first | assumption | linarith
  have hvsq' : ∀ j, a ≤ j → v j * v j ≤ 1 / 4 := by
    intro j hj; rw [hv, if_neg (by omega)]; split_ifs <;> first | assumption | linarith
  have hvlast : v (a + n) = 1 / 2 := by
    rw [hv, if_neg (by omega), if_pos rfl]
  have hsum1 : ∑ j ∈ range (a + n + 1), v j * v j = 1 := by
    have e : ∀ j, v j * v j = if j < a then p * p else if j = a + n then 1 / 4 else c * c := by
      intro j; rw [hv]; split_ifs <;> norm_num
    rw [sum_congr rfl fun j _ => e j, sum3]
    linarith
  have hsum2 : ∑ j ∈ range (a + n + 1), (if a ≤ j then v j * v j else 0) = 1 / 2 := by
    have e : ∀ j, (if a ≤ j then v j * v j else 0)
        = if j < a then 0 else if j = a + n then 1 / 4 else c * c := by
      intro j; rw [hv]
      by_cases h1 : j < a
      · rw [if_neg (by omega), if_pos h1]
      · rw [if_pos (by omega), if_neg h1, if_neg h1]
        split_ifs <;> norm_num
    rw [sum_congr rfl fun j _ => e j, sum3]
    linarith
  let w : Fin (a + n + 1) → ℝ := fun i => v i.val
  let V : Matrix (Fin (a + n + 1)) (Fin (a + n + 1)) ℝ := Matrix.vecMulVec w w
  have hdot : w ⬝ᵥ w = 1 := by
    rw [← hsum1]
    exact Fin.sum_univ_eq_sum_range (fun j => v j * v j) (a + n + 1)
  have hVV : V * V = V := by
    show Matrix.vecMulVec w w * Matrix.vecMulVec w w = Matrix.vecMulVec w w
    rw [Matrix.vecMulVec_mul_vecMulVec, hdot, one_smul]
  have hVt : V.transpose = V := Matrix.transpose_vecMulVec w w
  have hT : ∀ i j : Fin (a + n + 1),
      ((1 : Matrix (Fin (a + n + 1)) (Fin (a + n + 1)) ℝ) - (V + V)) i j
        = (if i = j then 1 else 0) - 2 * (v i.val * v j.val) := by
    intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, V, Matrix.vecMulVec_apply, w]
    ring
  have hneg : ∀ i j : Fin (a + n + 1), i ≠ j →
      ((1 : Matrix (Fin (a + n + 1)) (Fin (a + n + 1)) ℝ) - (V + V)) i j < 0 := by
    intro i j hij
    rw [hT, if_neg hij]
    have := mul_pos (hvpos i.val) (hvpos j.val)
    linarith
  have hpos : ∀ i : Fin (a + n + 1),
      0 < ((1 : Matrix (Fin (a + n + 1)) (Fin (a + n + 1)) ℝ) - (V + V)) i i := by
    intro i
    rw [hT, if_pos rfl]
    have := hvsq i.val
    linarith
  have hfil : ∑ j ∈ Finset.univ.filter (fun j : Fin (a + n + 1) => a ≤ j.val),
      v j.val * v j.val = 1 / 2 := by
    rw [Finset.sum_filter, ← hsum2]
    exact Fin.sum_univ_eq_sum_range (fun j => if a ≤ j then v j * v j else 0) (a + n + 1)
  have hrow : ∀ i : Fin (a + n + 1), a ≤ i.val →
      ∑ j ∈ Finset.univ.filter (fun j : Fin (a + n + 1) => a ≤ j.val),
        (((1 : Matrix (Fin (a + n + 1)) (Fin (a + n + 1)) ℝ) - (V + V)) i j) ^ 2
        = 1 - 2 * (v i.val * v i.val) := by
    intro i hi
    have e : ∀ j : Fin (a + n + 1),
        (((1 : Matrix (Fin (a + n + 1)) (Fin (a + n + 1)) ℝ) - (V + V)) i j) ^ 2
          = (if i = j then 1 - 4 * (v i.val * v i.val) else 0)
            + 4 * (v i.val * v i.val) * (v j.val * v j.val) := by
      intro j
      rw [hT]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl]; ring
      · rw [if_neg hij, if_neg hij]; ring
    rw [sum_congr rfl fun j _ => e j, sum_add_distrib, ← mul_sum, hfil, sum_ite_eq,
      if_pos (by simpa using hi)]
    ring
  refine ⟨1 - (V + V), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, hVt]
    simp only [sub_mul, mul_sub, add_mul, mul_add, one_mul, mul_one, hVV]
    abel
  · intro i j _
    by_cases hij : i = j
    · subst hij; exact (hpos i).ne'
    · exact (hneg i j hij).ne
  · intro i hi
    rw [hrow i hi]
    have := hvsq' i.val hi
    linarith
  · refine ⟨⟨a + n, by omega⟩, by simp, ?_⟩
    rw [hrow _ (by simp)]
    simp only [hvlast]
    linarith
  · intro i i' hi hi'
    have hii' : i ≠ i' := by
      intro h; rw [h] at hi; omega
    refine ⟨⟨i', hi', ?_⟩, ?_⟩
    · have h1 := hneg i i' hii'
      have h2 := hpos i'
      linarith
    · by_cases hl : i'.val = a + n
      · have hj : (⟨a, by omega⟩ : Fin (a + n + 1)) ≠ i' := by
          intro h; rw [← h] at hl; simp at hl; omega
        have hj2 : i ≠ (⟨a, by omega⟩ : Fin (a + n + 1)) := by
          intro h; rw [h] at hi; simp at hi
        refine ⟨⟨a, by omega⟩, le_refl _, ?_⟩
        have h1 := hneg i _ hj2
        have h2 := hneg i' _ (Ne.symm hj)
        linarith
      · have hj : (⟨a + n, by omega⟩ : Fin (a + n + 1)) ≠ i' := by
          intro h; rw [← h] at hl; simp at hl
        have hj2 : i ≠ (⟨a + n, by omega⟩ : Fin (a + n + 1)) := by
          intro h; rw [h] at hi; simp at hi
        refine ⟨⟨a + n, by omega⟩, by simp, ?_⟩
        have h1 := hneg i _ hj2
        have h2 := hneg i' _ (Ne.symm hj)
        linarith

end OMA.Aux225395

theorem OMA.solution : type_of% @OMA.S_mo_225395.main := by
  intro α ε hα hα1 hε hε2
  refine ⟨⌈2 / α⌉₊ + ⌈3 / (1 - α)⌉₊ + 3, fun m hm _ => ?_⟩
  have h1α : 0 < 1 - α := by linarith
  have hm1 : 2 / α ≤ (m : ℝ) := by
    have : (⌈2 / α⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈2 / α⌉₊ ≤ m)
    exact (Nat.le_ceil _).trans this
  have hm2 : 3 / (1 - α) ≤ (m : ℝ) := by
    have : (⌈3 / (1 - α)⌉₊ : ℝ) ≤ m := by exact_mod_cast (by omega : ⌈3 / (1 - α)⌉₊ ≤ m)
    exact (Nat.le_ceil _).trans this
  rw [div_le_iff₀ hα] at hm1
  rw [div_le_iff₀ h1α] at hm2
  have hm3 : 3 ≤ m := by omega
  have ha : 2 ≤ ⌊α * (m : ℝ)⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hb : ⌊α * (m : ℝ)⌋₊ ≤ m - 2 := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact OMA.Aux225395.key ε hε2 ⌊α * (m : ℝ)⌋₊ (m - 1 - ⌊α * (m : ℝ)⌋₊) ha (by omega) m (by omega)
