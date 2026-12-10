import OMAStatements.S_mo_301844
import Mathlib

-- Problem: mo-301844
-- Upstream: https://mathoverflow.net/questions/301844
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_301844
open Finset

lemma lagrange {n : ℕ} (x y : Fin n → ℝ) :
    ∑ i, ∑ j, (x i * y j - x j * y i) ^ 2 =
      2 * ((∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2) := by
  have e : ∀ i j, (x i * y j - x j * y i) ^ 2 =
      x i ^ 2 * y j ^ 2 + x j ^ 2 * y i ^ 2 - 2 * (x i * y i) * (x j * y j) := by
    intro i j; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

lemma pair_le {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (i j : Fin n) (hij : i ≠ j) :
    f i + f j ≤ ∑ k, f k := by
  have := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := Finset.univ) (f := f)
    (Finset.subset_univ _) (fun k _ _ => hf k)
  rwa [Finset.sum_pair hij] at this

end OMA.Aux_mo_301844

theorem OMA.solution : type_of% @OMA.S_mo_301844.main := by
  intro n v w
  set a : Fin n → ℝ := fun i => v i ^ 2 with ha
  set b : Fin n → ℝ := fun i => w i ^ 2 with hb
  have h4v : ∑ i, v i ^ 4 = ∑ i, a i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_); simp only [ha]; ring
  have h4w : ∑ i, w i ^ 4 = ∑ i, b i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_); simp only [hb]; ring
  have hA0 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB0 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [h4v, h4w, ← Real.sqrt_mul hA0]
  set s := Real.sqrt ((∑ i, a i ^ 2) * (∑ i, b i ^ 2)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := Real.mul_self_sqrt (mul_nonneg hA0 hB0)
  have ht : ∑ i, v i ^ 2 * w i ^ 2 = ∑ i, a i * b i := rfl
  rw [ht]
  set t := ∑ i, a i * b i with htdef
  have ht0 : 0 ≤ t := Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have L1 := OMA.Aux_mo_301844.lagrange v w
  have L2 := OMA.Aux_mo_301844.lagrange a b
  have hP : ∑ i, a i = ∑ i, v i ^ 2 := rfl
  have hQ : ∑ i, b i = ∑ i, w i ^ 2 := rfl
  have L3 : ∀ i j, (a i * b j - a j * b i) ^ 2 ≤ (s + t) * (v i * w j - v j * w i) ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    have e : (a i * b j - a j * b i) ^ 2 =
        (v i * w j - v j * w i) ^ 2 * (v i * w j + v j * w i) ^ 2 := by
      simp only [ha, hb]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _) |>.trans_eq (mul_comm _ _)
    have h1 : a i * b i + a j * b j ≤ t :=
      OMA.Aux_mo_301844.pair_le (fun k => a k * b k)
        (fun k => mul_nonneg (sq_nonneg _) (sq_nonneg _)) i j hij
    have h2 : a i ^ 2 + a j ^ 2 ≤ ∑ k, a k ^ 2 :=
      OMA.Aux_mo_301844.pair_le (fun k => a k ^ 2) (fun k => sq_nonneg _) i j hij
    have h3 : b i ^ 2 + b j ^ 2 ≤ ∑ k, b k ^ 2 :=
      OMA.Aux_mo_301844.pair_le (fun k => b k ^ 2) (fun k => sq_nonneg _) i j hij
    have h4 : a i * b j + a j * b i ≤ s := by
      rw [hs]
      apply Real.le_sqrt_of_sq_le
      have : (a i * b j + a j * b i) ^ 2 ≤ (a i ^ 2 + a j ^ 2) * (b i ^ 2 + b j ^ 2) := by
        nlinarith [sq_nonneg (a i * b i - a j * b j)]
      exact this.trans (mul_le_mul h2 h3 (by positivity) hA0)
    have h5 : (v i * w j + v j * w i) ^ 2 ≤
        a i * b j + a j * b i + (a i * b i + a j * b j) := by
      simp only [ha, hb]; nlinarith [sq_nonneg (v i * w i - v j * w j)]
    linarith
  have hsum : ∑ i, ∑ j, (a i * b j - a j * b i) ^ 2 ≤
      (s + t) * ∑ i, ∑ j, (v i * w j - v j * w i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    exact L3 i j
  rw [L1, L2, ← hP, ← hQ, ← htdef] at hsum
  rw [← hss] at hsum
  have hPQ : 0 ≤ (∑ i, a i) * (∑ i, b i) - (∑ i, v i * w i) ^ 2 := by
    have : 0 ≤ ∑ i, ∑ j, (v i * w j - v j * w i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    rw [L1, ← hP, ← hQ] at this; linarith
  rw [← hP, ← hQ]
  set R := (∑ i, a i) * (∑ i, b i) - (∑ i, v i * w i) ^ 2
  by_contra hcon
  have : 0 < s + t := by linarith
  nlinarith
