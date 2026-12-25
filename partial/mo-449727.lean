import OMAStatements.S_mo_449727
import Mathlib
-- ID: mo-449727
-- UTC: 2026-12-25T21:19:57Z
-- SHA: 4a0a97c94f3a658313ba96c5c80c951b3be4d18e
-- Model: GPT-6
-- It remains to construct cycles below each strict threshold with a
-- dimension-only volume bound, independently of the second Betti number.
open OMA.S_mo_449727 MeasureTheory Set
open scoped ContDiff

theorem OMA.partial_1 {M : Type} [TopologicalSpace M] {d n : ℕ}
    (A : Charts d M) (g : Tensor d M) {B : ℝ} (hB : 0 ≤ B)
    (hn : n ≠ 0) :
    let S :=
      {v : ℝ | ∃ (r : ℕ) (w : Fin r → ℚ) (s : Fin r → Simplex M 2)
          (a : Fin r → M) (f : Fin r → E 2 → E d),
        IntegralNonzeroCycle w s ∧
        (∀ i, (∀ z ∈ triangle, ContDiffAt ℝ ∞ (f i) z) ∧
          ∀ t : stdSimplex ℝ (Fin 3), s i t ∈ (A (a i)).source ∧
            f i ![t.val 1, t.val 2] = A (a i) (s i t)) ∧
        v = ∑ i, |(w i : ℝ)| * area g (a i) (f i)}
    stableTwoSystole A g ^ n ≤ B ↔
      (S.Nonempty → ∀ t : ℝ, 0 ≤ t → B < t ^ n → ∃ v ∈ S, v < t) := by
  intro S
  change sInf S ^ n ≤ B ↔ _
  have h : ∀ v ∈ S, 0 ≤ v := by
    rintro v ⟨r,w,s,a,f,_,_,rfl⟩
    apply Finset.sum_nonneg
    intro i _
    apply mul_nonneg (abs_nonneg _)
    unfold area
    exact integral_nonneg fun _ => Real.sqrt_nonneg _
  constructor
  · intro hb hs t ht hlt
    apply exists_lt_of_csInf_lt hs
    exact lt_of_not_ge fun he => (hb.trans_lt hlt).not_ge (pow_le_pow_left₀ ht he n)
  · intro H
    rcases S.eq_empty_or_nonempty with he | hs
    · simp [he, hn, hB]
    by_contra! hbad
    obtain ⟨v,hv,hlt⟩ := H hs _ (le_csInf hs h) hbad
    exact hlt.not_ge (csInf_le ⟨0,h⟩ hv)

#print axioms OMA.partial_1
