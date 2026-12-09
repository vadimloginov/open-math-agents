import OMAStatements.S_mo_182290
import Mathlib

-- Problem: mo-182290
-- Upstream: https://mathoverflow.net/questions/182290
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux182290
open Finset

variable {n : ℕ}

lemma sumB (X : Fin n → Fin n → ℝ) (f : Fin n → ℝ) :
    ∑ i, ∑ j, X i j * f i = ∑ i, (∑ j, X i j) * f i := by
  simp [Finset.sum_mul]

lemma sumA (X : Fin n → Fin n → ℝ) (hs : ∀ i j, X i j = X j i) (f : Fin n → ℝ) :
    ∑ i, ∑ j, X i j * f j = ∑ i, (∑ j, X i j) * f i := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs]

lemma t1 (X : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, X i j * X i a * X b j * X c d) =
      (∑ i, ∑ j, (X i j * ∑ a, X i a) * ∑ b, X b j) * ∑ c, ∑ d, X c d := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

lemma t2 (X : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, X i j * X i a * X i b * X c d) =
      (∑ i, ((∑ j, X i j) * (∑ a, X i a)) * (∑ b, X i b)) * ∑ c, ∑ d, X c d := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

lemma t3 (X : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, X i j * X i k * X a b * X a c) =
      (∑ i, ∑ j, ∑ k, X i j * X i k) * ∑ a, ∑ b, ∑ c, X a b * X a c := by
  rw [Finset.sum_mul]; refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]; refine sum_congr rfl fun k _ => ?_
  simp only [Finset.mul_sum, mul_assoc]

lemma sq_sum (X : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j, ∑ k, X i j * X i k = (∑ j, X i j) * (∑ k, X i k) := by
  rw [Finset.sum_mul_sum]

end OMA.Aux182290

open OMA.S_mo_182290 OMA.Aux182290 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_182290.main := by
  intro n X hs h01 hdiag
  have hX0 : ∀ i j, 0 ≤ X i j := fun i j => by rcases h01 i j with h | h <;> norm_num [h]
  have hdeg : ∀ i, ∑ j, X i j = deg X i := fun _ => rfl
  have hcol : ∀ j, ∑ i, X i j = deg X j := fun j => sum_congr rfl fun i _ => hs i j
  have hdn : ∀ i, 0 ≤ deg X i := fun i => sum_nonneg fun j _ => hX0 i j
  set S := ∑ i, deg X i with hS
  set Q := ∑ i, deg X i * deg X i with hQ
  set C := ∑ i, deg X i * deg X i * deg X i with hC
  set P := ∑ i, ∑ j, X i j * deg X i * deg X j with hP
  have hSS : ∑ c, ∑ d, X c d = S := by simp only [hdeg]; rfl
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => hdn i
  have hnum : numer X = P * S - Q * Q := by
    unfold numer
    rw [t1, t3, hSS]
    simp only [sq_sum, hdeg, hcol]; rfl
  have hden : denom X = C * S - Q * Q := by
    unfold denom
    rw [t2, t3, hSS]
    simp only [sq_sum, hdeg]; rfl
  have e1 : ∑ i, ∑ j, X i j * (deg X i * deg X i) = C := by
    rw [sumB]; simp only [hdeg]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ j, X i j * (deg X j * deg X j) = C := by
    rw [sumA X hs]; simp only [hdeg]; exact sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, ∑ j, X i j * deg X i = Q := by
    rw [sumB]; simp only [hdeg]; rfl
  have e4 : ∑ i, ∑ j, X i j * deg X j = Q := by
    rw [sumA X hs]; simp only [hdeg]; rfl
  have hCP : ∑ i, ∑ j, X i j * (deg X i - deg X j) ^ 2 = 2 * C - 2 * P := by
    have : ∀ i j, X i j * (deg X i - deg X j) ^ 2 = X i j * (deg X i * deg X i) +
        X i j * (deg X j * deg X j) - 2 * (X i j * deg X i * deg X j) := fun i j => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, e1, e2, hP]
    ring
  have hW1 : ∑ i, ∑ j, X i j * (deg X i + deg X j) = 2 * Q := by
    have : ∀ i j, X i j * (deg X i + deg X j) = X i j * deg X i + X i j * deg X j :=
      fun i j => by ring
    simp only [this, sum_add_distrib, e3, e4]
    ring
  have hW2 : ∑ i, ∑ j, X i j * (deg X i + deg X j) ^ 2 = 2 * C + 2 * P := by
    have : ∀ i j, X i j * (deg X i + deg X j) ^ 2 = X i j * (deg X i * deg X i) +
        X i j * (deg X j * deg X j) + 2 * (X i j * deg X i * deg X j) := fun i j => by ring
    simp only [this, sum_add_distrib, ← mul_sum, e1, e2, hP]
    ring
  have hCS : (∑ i, ∑ j, X i j * (deg X i + deg X j)) ^ 2 ≤
      (∑ i, ∑ j, X i j) * ∑ i, ∑ j, X i j * (deg X i + deg X j) ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun i j => X i j * (deg X i + deg X j)),
      ← Fintype.sum_prod_type' (fun i j => X i j),
      ← Fintype.sum_prod_type' (fun i j => X i j * (deg X i + deg X j) ^ 2)]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => hX0 _ _)
      (fun x _ => mul_nonneg (hX0 _ _) (sq_nonneg _)) (fun x _ => le_of_eq (by ring))
  rw [hW1, hW2, hSS] at hCS
  have hPC : P ≤ C := by
    have : 0 ≤ ∑ i, ∑ j, X i j * (deg X i - deg X j) ^ 2 :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hX0 i j) (sq_nonneg _)
    linarith
  have hLag : 2 * (C * S - Q * Q) = ∑ i, ∑ k, deg X i * deg X k * (deg X i - deg X k) ^ 2 := by
    have : ∀ i k, deg X i * deg X k * (deg X i - deg X k) ^ 2 =
        deg X i * (deg X k * deg X k * deg X k) + deg X i * deg X i * deg X i * deg X k
        - 2 * (deg X i * deg X i * (deg X k * deg X k)) := fun i k => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    ring
  have hterm : ∀ i k, 0 ≤ deg X i * deg X k * (deg X i - deg X k) ^ 2 := fun i k =>
    mul_nonneg (mul_nonneg (hdn i) (hdn k)) (sq_nonneg _)
  have hden0 : 0 ≤ denom X := by
    have : 0 ≤ ∑ i, ∑ k, deg X i * deg X k * (deg X i - deg X k) ^ 2 :=
      sum_nonneg fun i _ => sum_nonneg fun k _ => hterm i k
    rw [hden]; linarith
  refine ⟨hden0, ?_, ?_⟩
  · rw [abs_le, hnum, hden]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hPC hS0]
  · have key : denom X = 0 ↔ ∀ i k, deg X i * deg X k * (deg X i - deg X k) ^ 2 = 0 := by
      have h2 : denom X = 0 ↔ ∑ i, ∑ k, deg X i * deg X k * (deg X i - deg X k) ^ 2 = 0 := by
        rw [← hLag, hden]; constructor <;> intro h <;> linarith
      rw [h2, sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun k _ => hterm i k)]
      simp only [mem_univ, true_implies]
      exact forall_congr' fun i => sum_eq_zero_iff_of_nonneg (fun k _ => hterm i k) |>.trans
        (by simp only [mem_univ, true_implies])
    rw [key]
    constructor
    · intro h i j hi hj
      have h1 := (mul_eq_zero.1 (h i j)).resolve_left (by positivity)
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
      linarith
    · intro h i k
      rcases (hdn i).eq_or_lt with hi | hi
      · rw [← hi]; ring
      rcases (hdn k).eq_or_lt with hk | hk
      · rw [← hk]; ring
      rw [h i k hi hk]; ring
