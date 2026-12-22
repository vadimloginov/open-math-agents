import OMAStatements.S_arxiv_2406_14032
import Mathlib
-- ID: arxiv-2406.14032
-- UTC: 2026-12-22T17:02:05Z
-- Source: b83f53088e80ac25b4bd1548126cf25f3219072e
-- Model: GPT-6
-- It remains to produce, for each finite set of normalized sine
-- constraints, a rational derivation satisfying them and moving pi.

open OMA.S_arxiv_2406_14032 Real

theorem OMA.partial_1 {x : ℝ} (hx : Constructible x) :
    ∃ s : Finset ℝ, ∀ D : Derivation ℚ ℝ ℝ,
      (∀ t ∈ s, D (sin (π * t)) = π * cos (π * t) * D t) → D x = 0 := by
  classical
  induction hx with
  | one => exact ⟨∅, fun D _ => D.map_one_eq_zero⟩
  | add _ _ ih ik | sub _ _ ih ik | mul _ _ ih ik | div _ _ _ ih ik =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨r, hr⟩ := ik
    refine ⟨s ∪ r, fun D h => ?_⟩
    have a := hs D (fun t ht => h t (Finset.mem_union_left _ ht))
    have b := hr D (fun t ht => h t (Finset.mem_union_right _ ht))
    simp [map_add, map_sub, D.leibniz, D.leibniz_div, a, b]
  | @sqrt x _ hp ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun D h => ?_⟩
    have e := D.leibniz (√x) (√x)
    rw [Real.mul_self_sqrt hp.le, hs D h, smul_eq_mul] at e
    exact (mul_eq_zero.mp (show √x * D (√x) = 0 by linarith)).resolve_left
      (Real.sqrt_pos.mpr hp).ne'
  | @angle x _ ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨insert x s, fun D h => ?_⟩
    rw [h x (by simp), hs D (fun t ht => h t (Finset.mem_insert_of_mem ht)), mul_zero]
  | @reverseAngle x _ hx ih =>
    obtain ⟨s, hs⟩ := ih
    let y := arcsin x / π
    refine ⟨insert y s, fun D h => ?_⟩
    have hd := hs D (fun t ht => h t (Finset.mem_insert_of_mem ht))
    have hy : π * y = arcsin x := mul_div_cancel₀ _ pi_ne_zero
    have e := h y (by simp)
    rw [hy, sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2, hd] at e
    rcases lt_or_eq_of_le hx with lt | eq
    · have hn : cos (arcsin x) ≠ 0 := by
        intro hz
        have hs' := sin_sq_add_cos_sq (arcsin x)
        rw [sin_arcsin (abs_le.mp hx).1 (abs_le.mp hx).2, hz] at hs'
        nlinarith [(abs_lt.mp lt).1, (abs_lt.mp lt).2]
      exact (mul_eq_zero.mp e.symm).resolve_left (mul_ne_zero pi_ne_zero hn)
    · have h2 : D 2 = 0 := by
        rw [← one_add_one_eq_two, D.map_add, D.map_one_eq_zero, zero_add]
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp eq with rfl | rfl
      · rw [arcsin_one, div_right_comm, div_self pi_ne_zero, D.leibniz_div]
        simp [h2, D.map_one_eq_zero]
      · rw [arcsin_neg_one, neg_div, div_right_comm, div_self pi_ne_zero, map_neg, D.leibniz_div]
        simp [h2, D.map_one_eq_zero]

theorem OMA.partial_2 (h : ∀ s : Finset ℝ, ∃ D : Derivation ℚ ℝ ℝ,
    D π ≠ 0 ∧ ∀ t ∈ s, D (sin (π * t)) = π * cos (π * t) * D t) :
    ¬ Constructible π := by
  intro hc
  obtain ⟨s, hs⟩ := OMA.partial_1 hc
  obtain ⟨D, hd, he⟩ := h s
  exact hd (hs D he)

