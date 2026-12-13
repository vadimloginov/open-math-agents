import OMAStatements.S_mo_497827
import Mathlib

-- Problem: mo-497827
-- Upstream: https://mathoverflow.net/questions/497827
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_497827
open OMA.S_mo_497827

lemma comparison {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hle : q ≤ p) (hf : ∀ j x, 0 ≤ f j x) :
    tlNorm p q f ≤ besovNorm p q f := by
  have hr : 1 ≤ p / q := (one_le_div hq).2 hle
  have hi : 1 / (p / q) = q / p := by field_simp
  have hn (j x) := Real.rpow_nonneg (hf j x) q
  have hm (s : Finset (Fin m)) :
      (∑ x, (∑ j ∈ s, f j x ^ q) ^ (p / q)) ^ (q / p) ≤
        ∑ j ∈ s, (∑ x, f j x ^ p) ^ (q / p) := by
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow (show p / q ≠ 0 by positivity),
        Real.zero_rpow (show q / p ≠ 0 by positivity)]
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      have h := Real.Lp_add_le_of_nonneg Finset.univ (f := fun x => f j x ^ q)
        (g := fun x => ∑ k ∈ s, f k x ^ q) hr (fun x _ => hn j x)
        (fun x _ => Finset.sum_nonneg fun k _ => hn k x)
      have he (x) : (f j x ^ q) ^ (p / q) = f j x ^ p := by
        rw [← Real.rpow_mul (hf j x), show q * (p / q) = p by field_simp]
      simp only [hi, he] at h
      exact h.trans (add_le_add le_rfl ih)
  have hnon : 0 ≤ ∑ x, (∑ j, f j x ^ q) ^ (p / q) :=
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg
      (Finset.sum_nonneg fun j _ => hn j x) _
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hnon _) (hm Finset.univ)
    (show 0 ≤ 1 / q by positivity)
  rw [← Real.rpow_mul hnon, show q / p * (1 / q) = 1 / p by field_simp] at h
  exact h

end OMA.Aux_mo_497827

open OMA.S_mo_497827 OMA.Aux_mo_497827

theorem OMA.solution : type_of% @OMA.S_mo_497827.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n p q f
    exact comparison p q f
  · intro m n p f hp hf
    apply le_antisymm (comparison p p f hp hp le_rfl hf)
    exact comparison p p (fun x j => f j x) hp hp le_rfl (fun x j => hf j x)
  · intro m n p q f hp hq hle hf
    exact comparison q p (fun x j => f j x) hq hp hle (fun x j => hf j x)
  · intro p q hp hq diag
    have ht : tlNorm p q diag = (2 : ℝ) ^ (1 / p) := by
      norm_num [tlNorm, diag, Fin.sum_univ_two, Real.zero_rpow hq.ne']
    have hb : besovNorm p q diag = (2 : ℝ) ^ (1 / q) := by
      norm_num [besovNorm, diag, Fin.sum_univ_two, Real.zero_rpow hp.ne']
    refine ⟨ht, hb, ?_⟩
    rw [ht, hb]
    exact ⟨fun h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      (one_div_lt_one_div_of_lt hq h), fun h =>
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (one_div_lt_one_div_of_lt hp h)⟩
