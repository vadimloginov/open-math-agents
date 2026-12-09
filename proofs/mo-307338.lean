import OMAStatements.S_mo_307338
import Mathlib

-- Problem: mo-307338
-- Upstream: https://mathoverflow.net/questions/307338
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux307338

open Finset OMA.S_mo_307338

lemma key (m : ℕ) (a : Fin (m + 1) → ℝ) (ha : ∀ i, 0 < a i) (r : ℝ) (hr : 0 < r)
    (hP : (∏ i, a i) = r ^ (m + 1)) :
    areaSq (fun _ : Fin (m + 1) => r) ≤ areaSq a ∧
    (areaSq (fun _ : Fin (m + 1) => r) = areaSq a ↔ ∀ i, a i = r) := by
  have hy : ∀ i, ∏ j ∈ Finset.univ.erase i, a j = r ^ (m + 1) / a i := by
    intro i
    rw [eq_div_iff (ha i).ne', ← hP]
    exact Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hc : areaSq (fun _ : Fin (m + 1) => r) = ((m + 1 : ℕ) : ℝ) * (r ^ m) ^ 2 := by
    simp [areaSq, Finset.prod_const, Finset.card_erase_of_mem]
  have ha' : areaSq a = ∑ i, (r ^ (m + 1) / a i) ^ 2 := by
    unfold areaSq
    exact Finset.sum_congr rfl (fun i _ => by rw [hy i])
  set y : Fin (m + 1) → ℝ := fun i => (r ^ (m + 1) / a i) ^ 2 with hydef
  have hypos : ∀ i, 0 < y i := fun i => by
    have := ha i
    simp only [hydef]
    positivity
  have hprod : ∏ i, y i = ((r ^ m) ^ 2) ^ (m + 1) := by
    simp only [hydef, Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hP]
    have : r ^ (m + 1) ≠ 0 := by positivity
    field_simp
    ring
  set w : ℝ := (((m + 1 : ℕ) : ℝ))⁻¹ with hw
  have hwpos : 0 < w := by positivity
  have hwsum : ∑ _i : Fin (m + 1), w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hw]
    exact mul_inv_cancel₀ (by positivity)
  have hgeom : ∏ i, y i ^ w = (r ^ m) ^ 2 := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => (hypos i).le), hprod, hw]
    exact Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero m)
  have hsum : ∑ i, w * y i = w * areaSq a := by
    rw [ha', Finset.mul_sum]
  have hM : ((m + 1 : ℕ) : ℝ) * w = 1 := by
    rw [hw]; exact mul_inv_cancel₀ (by positivity)
  have amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => w) y
    (fun _ _ => hwpos.le) hwsum (fun i _ => (hypos i).le)
  rw [hgeom, hsum] at amgm
  have hMpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hA : areaSq a = ((m + 1 : ℕ) : ℝ) * (w * areaSq a) := by
    rw [← mul_assoc, hM, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hc, hA]
    exact mul_le_mul_of_nonneg_left amgm hMpos.le
  · constructor
    · intro h i
      have heq : ∏ i, y i ^ w = ∑ i, w * y i := by
        rw [hgeom, hsum]
        have : ((m + 1 : ℕ) : ℝ) * (r ^ m) ^ 2 = ((m + 1 : ℕ) : ℝ) * (w * areaSq a) := by
          rw [← hA, ← hc, h]
        exact mul_left_cancel₀ hMpos.ne' this
      have hiff := (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' Finset.univ (fun _ => w) y
        (fun _ _ => hwpos.le) hwsum (fun i _ => (hypos i).le)).1 heq i (Finset.mem_univ i)
        hwpos.ne'
      rw [← heq, hgeom] at hiff
      have h2 : r ^ (m + 1) / a i = r ^ m := by
        have h1 : 0 ≤ r ^ (m + 1) / a i := by have := ha i; positivity
        have h3 : (0 : ℝ) ≤ r ^ m := by positivity
        exact (sq_eq_sq₀ h1 h3).1 hiff
      have hai := (ha i).ne'
      rw [div_eq_iff hai, pow_succ] at h2
      have : r ^ m ≠ 0 := by positivity
      exact (mul_left_cancel₀ this h2).symm
    · intro h
      have : a = fun _ => r := funext h
      rw [this]

end OMA.Aux307338

theorem OMA.solution : type_of% @OMA.S_mo_307338.main := by
  intro n a ha r hr hr1 hP
  have hlast := ha (Fin.last (n + 2))
  have hinv : 1 ≤ 1 / a (Fin.last (n + 2)) := by
    rw [le_div_iff₀ hlast.1]; linarith [hlast.2]
  have hk := OMA.Aux307338.key (n + 2) a (fun i => (ha i).1) r hr hP
  refine ⟨?_, ?_, ?_, ?_, hk.1, hk.2⟩
  · intro x
    simp [OMA.S_mo_307338.clipped]
  · intro x
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, zero_le_one, le_refl _, ?_⟩
      have : 0 ≤ ∑ i, x i / a i.castSucc :=
        Finset.sum_nonneg (fun i _ => div_nonneg (h.1 i).1 (ha _).1.le)
      linarith
  · simp [OMA.S_mo_307338.clipped]
  · refine ⟨⟨fun i => by simp, by norm_num⟩, zero_le_one, le_refl _, ?_⟩
    simpa using hinv
