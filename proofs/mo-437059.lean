import OMAStatements.S_mo_437059
import Mathlib

-- Problem: mo-437059
-- Upstream: https://mathoverflow.net/questions/437059
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux437059
open OMA.S_mo_437059

lemma pm_sum (f : ℝ → ℝ) : ∑ s ∈ pm, f s = f 1 + f (-1) := by
  rw [pm, Finset.sum_pair (by norm_num)]

lemma sym_sum {n : ℕ} (h : Fin n → Fin n → ℝ) (hs : ∀ i j, h i j = h j i) :
    2 * ∑ i, ∑ j ∈ Finset.Ioi i, h i j = ∑ i, ∑ j, h i j - ∑ i, h i i := by
  have e1 : ∀ i, ∑ j ∈ Finset.Ioi i, h i j = ∑ j, if i < j then h i j else 0 := by
    intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
  have e2 : ∑ i, ∑ j, h i j = ∑ i, ∑ j, ((if i < j then h i j else 0)
      + (if j < i then h i j else 0) + (if i = j then h i j else 0)) := by
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, hij.ne, not_lt.mpr hij.le]
    · subst hij; simp
    · simp [hij, hij.ne', not_lt.mpr hij.le]
  have e3 : ∑ i, ∑ j, (if j < i then h i j else 0)
      = ∑ i, ∑ j, (if i < j then h i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hs]
  have e4 : ∑ i, ∑ j, (if i = j then h i j else 0) = ∑ i, h i i := by
    simp
  rw [e2]
  simp only [Finset.sum_add_distrib]
  rw [e3, e4]
  simp only [e1]
  ring

lemma sumLong_eq {n : ℕ} (l : Fin n → ℝ) :
    sumLong l = (4 * n - 16) * ∑ i, l i ^ 4 + 12 * (∑ i, l i ^ 2) ^ 2 := by
  have hin : ∀ a b : ℝ, ∑ s ∈ pm, ∑ t ∈ pm, (s * a + t * b) ^ 4
      = 4 * a ^ 4 + 24 * (a ^ 2 * b ^ 2) + 4 * b ^ 4 := by
    intro a b; simp only [pm_sum]; ring
  have hs := sym_sum (fun i j => 4 * l i ^ 4 + 24 * (l i ^ 2 * l j ^ 2) + 4 * l j ^ 4)
    (by intro i j; ring)
  have hsq : (∑ i, l i ^ 2) ^ 2 = ∑ i, ∑ j, l i ^ 2 * l j ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hfull : ∑ i, ∑ j, (4 * l i ^ 4 + 24 * (l i ^ 2 * l j ^ 2) + 4 * l j ^ 4)
      = 8 * n * ∑ i, l i ^ 4 + 24 * ∑ i, ∑ j, l i ^ 2 * l j ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hdiag : ∑ i, (4 * l i ^ 4 + 24 * (l i ^ 2 * l i ^ 2) + 4 * l i ^ 4)
      = 32 * ∑ i, l i ^ 4 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_); ring
  unfold sumLong
  simp only [hin]
  rw [hfull, hdiag] at hs
  rw [hsq]
  linarith

lemma sumShort_eq {n : ℕ} (c : ℝ) (l : Fin n → ℝ) :
    sumShort c l = 2 * c ^ 4 * ∑ i, l i ^ 4 := by
  unfold sumShort
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [pm_sum]; ring

lemma sumA_eq {m : ℕ} (l : Fin m → ℝ) :
    sumA l = 2 * m * ∑ i, l i ^ 4 - 8 * (∑ i, l i) * (∑ i, l i ^ 3)
      + 6 * (∑ i, l i ^ 2) ^ 2 := by
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, (l i - l j) ^ 4 = ∑ j, (l i - l j) ^ 4 := by
    intro i; rw [Finset.sum_erase]; simp
  have hexp : ∀ i j, (l i - l j) ^ 4 = l i ^ 4 - 4 * (l i ^ 3 * l j) + 6 * (l i ^ 2 * l j ^ 2)
      - 4 * (l i * l j ^ 3) + l j ^ 4 := by intro i j; ring
  unfold sumA
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  simp only [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  ring

/-- test vectors -/
def e0 {k : ℕ} : Fin (k + 2) → ℝ := fun i => if (i : ℕ) = 0 then 1 else 0
def e01 {k : ℕ} : Fin (k + 2) → ℝ := fun i => if (i : ℕ) < 2 then 1 else 0

lemma e0_p (k : ℕ) (p : ℕ) (hp : p ≠ 0) : ∑ i, (e0 (k := k) i) ^ p = 1 := by
  rw [Fin.sum_univ_succ]
  simp [e0, hp]

lemma e01_p (k : ℕ) (p : ℕ) (hp : p ≠ 0) : ∑ i, (e01 (k := k) i) ^ p = 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [e01, hp]
  norm_num

lemma alpha_zero {k : ℕ} (α : ℝ) (S : (Fin (k + 2) → ℝ) → ℝ)
    (hS : ∀ l, S l = α * ∑ i, l i ^ 4 + 12 * (∑ i, l i ^ 2) ^ 2)
    (h : Admits S (fun _ => True)) : α = 0 := by
  obtain ⟨N, hN⟩ := h
  have h1 := hN e0 trivial
  have h2 := hN e01 trivial
  rw [hS, e0_p k 4 (by norm_num), e0_p k 2 (by norm_num)] at h1
  rw [hS, e01_p k 4 (by norm_num), e01_p k 2 (by norm_num)] at h2
  linarith

def a1 {k : ℕ} : Fin (k + 4) → ℝ := fun i =>
  if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then -1 else 0
def a2 {k : ℕ} : Fin (k + 4) → ℝ := fun i =>
  if (i : ℕ) < 2 then 1 else if (i : ℕ) < 4 then -1 else 0

lemma a1_sum (k : ℕ) (p : ℕ) (hp : p ≠ 0) :
    ∑ i, (a1 (k := k) i) ^ p = 1 + (-1) ^ p := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [a1, hp]

lemma a2_sum (k : ℕ) (p : ℕ) (hp : p ≠ 0) :
    ∑ i, (a2 (k := k) i) ^ p = 2 + 2 * (-1) ^ p := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [a2, Fin.val_succ, Fin.val_zero]
  norm_num [hp]
  rw [Finset.sum_eq_zero (fun x _ => if_neg (by omega))]
  ring

lemma a1_sum1 (k : ℕ) : ∑ i, a1 (k := k) i = 0 := by
  have := a1_sum k 1 (by norm_num); simpa using this

lemma a2_sum1 (k : ℕ) : ∑ i, a2 (k := k) i = 0 := by
  have := a2_sum k 1 (by norm_num); norm_num at this; simpa using this

end OMA.Aux437059

open OMA.S_mo_437059 OMA.Aux437059 in
theorem OMA.solution : type_of% @OMA.S_mo_437059.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    constructor
    · intro h
      by_contra hc
      push Not at hc
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      obtain ⟨N, hN⟩ := h
      have h1 := hN (a1 (k := k)) (a1_sum1 k)
      have h2 := hN (a2 (k := k)) (a2_sum1 k)
      rw [sumA_eq, a1_sum1, a1_sum k 4 (by norm_num), a1_sum k 2 (by norm_num)] at h1
      rw [sumA_eq, a2_sum1, a2_sum k 4 (by norm_num), a2_sum k 2 (by norm_num)] at h2
      push_cast at h1 h2
      have hk : (0 : ℝ) ≤ k := by positivity
      nlinarith
    · intro hn2
      interval_cases n
      · refine ⟨8, fun l hl => ?_⟩
        rw [sumA_eq]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hl ⊢
        have h1 : l (Fin.succ 0) = -l 0 := by linarith
        rw [h1]; push_cast; ring
      · refine ⟨9, fun l hl => ?_⟩
        rw [sumA_eq]
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hl ⊢
        have h2 : l (Fin.succ (Fin.succ 0)) = -l 0 - l (Fin.succ 0) := by linarith
        rw [h2]; push_cast; ring
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    intro h
    have := alpha_zero (4 * ((k + 2 : ℕ) : ℝ) - 16 + 2) _ (fun l => by
      rw [sumLong_eq, sumShort_eq]; ring) h
    push_cast at this
    have h6 : ((4 * k : ℕ) : ℝ) = 6 := by push_cast; linarith
    have : 4 * k = 6 := by exact_mod_cast h6
    omega
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    intro h
    have := alpha_zero (4 * ((k + 2 : ℕ) : ℝ) - 16 + 32) _ (fun l => by
      rw [sumLong_eq, sumShort_eq]; ring) h
    push_cast at this
    linarith
  · intro n hn
    constructor
    · intro h
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have := alpha_zero (4 * ((k + 2 : ℕ) : ℝ) - 16) _ (fun l => by
        rw [sumLong_eq]) h
      push_cast at this
      have : (k : ℝ) = 2 := by linarith
      have : k = 2 := by exact_mod_cast this
      omega
    · rintro rfl
      refine ⟨12, fun l _ => ?_⟩
      rw [sumLong_eq]; push_cast; ring
  · refine ⟨90, fun l hl => ?_⟩
    simp only [Fin.sum_univ_three] at hl
    have h2 : l 2 = -l 0 - l 1 := by linarith
    unfold sumG2
    simp only [pm_sum, Fin.sum_univ_three]
    rw [h2]; ring
  · refine ⟨15, fun l _ => ?_⟩
    unfold sumF4
    rw [sumLong_eq, sumShort_eq]
    simp only [pm_sum, Fin.sum_univ_four]
    push_cast; ring
