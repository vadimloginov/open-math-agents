import OMAStatements.S_mo_394542
import Mathlib

-- Problem: mo-394542
-- Upstream: https://mathoverflow.net/questions/394542
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped BigOperators


namespace OMA.Aux_mo_394542
open OMA.S_mo_394542 Finset
variable {n : ℕ} {K : Type} [Field K] {B : Fin n → Fin n → ℤ}

lemma diff (a : ℤ) : intPos a - intNeg a = a := by
  unfold intPos intNeg
  split_ifs <;> omega

lemma flipP (a : ℤ) : intPos (-a) = intNeg a := by
  simp [intPos, intNeg]

lemma flipN (a : ℤ) : intNeg (-a) = intPos a := by
  simp [intPos, intNeg]

lemma diag (h : IsSkewSymm B) (k : Fin n) : B k k = 0 := by
  have := h k k
  omega

lemma matrix (h : IsSkewSymm B) (k : Fin n) :
    IsSkewSymm (mutMat B k) ∧ mutMat (mutMat B k) k = B := by
  constructor
  · intro i j
    unfold mutMat
    rw [h i j, h k j, h i k, flipP, flipP, flipN, flipN]
    simp only [or_comm (a := j = k)]
    split <;> ring
  · funext i j
    simp only [mutMat, or_true, true_or, if_true, flipP, flipN]
    split <;> ring

lemma combine {t : K} (ht : t ≠ 0) (f : Fin n → ℤ) :
    (∏ i, t ^ f i) = t ^ (∑ i, f i) := by
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, zpow_add₀ ht]

lemma nullProd (v : Fin n → ℤ) (lam : Fin n → K)
    (hv : ∀ j, ∑ i, v i * B i j = 0) (hl : ∀ j, lam j ≠ 0) :
    (∏ i, ensembleMap B lam i ^ v i) = 1 := by
  simp only [ensembleMap, ← prod_zpow, ← zpow_mul]
  rw [prod_comm]
  apply prod_eq_one
  intro j _
  rw [combine (hl j)]
  simp [mul_comm _ (v _), hv]

lemma xform (k i : Fin n) (x : Fin n → K) (hi : i ≠ k) (hx : x k ≠ 0) :
    mutX B k x i = x i * x k ^ intPos (B i k) * (1 + x k) ^ (-B i k) := by
  unfold mutX intPos
  rw [if_neg hi]
  split
  · rw [show 1 + (x k)⁻¹ = (1 + x k) / x k by field_simp; ring, div_zpow,
      zpow_neg (x k), div_inv_eq_mul]
    ring
  · simp

lemma update (i j k : Fin n) (hi : i ≠ k) (hj : j ≠ k) :
    mutMat B k i j = B i j + B k j * intPos (B i k) + intNeg (B k j) * B i k := by
  simp only [mutMat, hi, hj, false_or, if_false]
  linear_combination intNeg (B k j) * (diff (B i k)) + intPos (B i k) * (diff (B k j))

lemma equiv (k : Fin n) (l : Fin n → K) (h : IsSkewSymm B) (hl : ∀ j, l j ≠ 0) :
    ensembleMap (mutMat B k) (mutA B k l) = mutX B k (ensembleMap B l) := by
  funext i
  by_cases hi : i = k
  · subst i
    simp only [mutX, if_true, ensembleMap, ← prod_inv_distrib]
    apply prod_congr rfl
    intro j _
    by_cases hj : j = k
    · simp [hj, mutMat, diag h]
    · simp [mutMat, mutA, hj]
  let P := ∏ j, l j ^ intPos (B k j)
  let N := ∏ j, l j ^ intNeg (B k j)
  have hn : N ≠ 0 := prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hl j)
  have hx : ensembleMap B l k ≠ 0 := prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hl j)
  have hs : P + N = N * (1 + ensembleMap B l k) := by
    have e : P = N * ensembleMap B l k := by
      unfold P N ensembleMap
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro j _
      rw [← zpow_add₀ (hl j), show intNeg (B k j) + B k j = intPos (B k j) by
        have := diff (B k j)
        omega]
    rw [e]
    ring
  rw [xform k i _ hi hx]
  calc
    _ = ∏ j, l j ^ B i j * (l j ^ B k j) ^ intPos (B i k) *
        (l j ^ intNeg (B k j)) ^ B i k * (if j = k then (P + N) ^ (-B i k) else 1) := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = k
      · subst j
        simp only [mutMat, or_true, if_true, mutA, diag h, zpow_zero, one_zpow,
          show intNeg 0 = 0 by rfl, mul_one, div_zpow, zpow_neg, P, N]
        rw [inv_div, div_eq_mul_inv]
      · rw [update i j k hi hj, if_neg hj, mul_one]
        simp only [mutA, if_neg hj, zpow_add₀ (hl j), zpow_mul]
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_zpow, prod_zpow,
        prod_ite_eq', if_pos (mem_univ k), hs, mul_zpow, zpow_neg N]
      change ensembleMap B l i * ensembleMap B l k ^ intPos (B i k) * N ^ B i k *
        ((N ^ B i k)⁻¹ * _) = _
      rw [← mul_assoc, mul_inv_cancel_right₀ (zpow_ne_zero _ hn)]

lemma casMat (k : Fin n) (v : Fin n → ℤ) (h : IsSkewSymm B)
    (hv : ∀ j, ∑ i, v i * B i j = 0) (j : Fin n) :
    ∑ i, mutCasimir B k v i * mutMat B k i j = 0 := by
  by_cases hj : j = k
  · subst j
    rw [← neg_zero, ← hv k, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = k
    · simp [hi, mutMat, diag h]
    · simp [mutCasimir, hi, mutMat]
  let S := ∑ i, v i * intPos (B i k)
  calc
    _ = ∑ i, (v i * B i j + v i * intPos (B i k) * B k j +
        v i * B i k * intNeg (B k j) - (if i = k then S * B k j else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = k
      · subst i
        simp only [mutCasimir, mutMat, true_or, if_true, diag h, show intPos 0 = 0 by rfl, S]
        ring
      · rw [update i j k hi hj]
        simp only [mutCasimir, if_neg hi]
        ring
    _ = 0 := by
      simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, hv, sum_ite_eq',
        mem_univ, if_true, S]
      ring

lemma casProd (k : Fin n) (v : Fin n → ℤ) (x : Fin n → K) (h : IsSkewSymm B)
    (hv : ∀ j, ∑ i, v i * B i j = 0) (hx : ∀ i, x i ≠ 0) (hp : 1 + x k ≠ 0) :
    (∏ i, mutX B k x i ^ mutCasimir B k v i) = ∏ i, x i ^ v i := by
  let S := ∑ i, v i * intPos (B i k)
  calc
    _ = ∏ i, x i ^ v i * x k ^ (v i * intPos (B i k)) *
        (1 + x k) ^ (-(v i * B i k)) * (if i = k then x k ^ (-S) else 1) := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i = k
      · subst i
        simp only [mutX, mutCasimir, if_true, diag h, show intPos 0 = 0 by rfl,
          mul_zero, neg_zero, zpow_zero, mul_one, inv_zpow, S]
        rw [← zpow_neg, neg_add, neg_neg, zpow_add₀ (hx k)]
      · rw [xform k i x hi (hx k)]
        simp only [mutCasimir, if_neg hi, mul_one, mul_zpow, ← zpow_mul,
          neg_mul, mul_comm (v i)]
    _ = _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, combine (hx k),
        combine hp, sum_neg_distrib, hv, neg_zero, zpow_zero, mul_one,
        prod_ite_eq', if_pos (mem_univ k), zpow_neg, mul_inv_cancel_right₀ (zpow_ne_zero _ (hx k))]

end OMA.Aux_mo_394542

open OMA.Aux_mo_394542 OMA.S_mo_394542 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_394542.main := by
  refine ⟨fun B k h => matrix h k, ?_, ?_, ?_, ?_⟩
  · intro n K inst B k l h hl
    exact equiv k l h hl
  · intro n K inst B v l hv hl
    exact nullProd v l hv hl
  · intro n K inst B k v x h hv hx hp
    exact ⟨casMat k v h hv, casProd k v x h hv hx hp⟩
  · intro n K inst B u t l hu ht
    funext i
    simp only [ensembleMap, mul_zpow, ← zpow_mul, prod_mul_distrib]
    rw [combine ht]
    simp [mul_comm (u _), hu]
