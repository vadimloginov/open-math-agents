import OMAStatements.S_arxiv_2508_08459
import Mathlib
-- ID: arxiv-2508.08459
-- UTC: 2026-12-26T18:48:40Z
-- SHA: c578c6645fdc8dc185b607370344e78aa9421956
-- Model: GPT-6
-- Locality stabilizes Taylor coefficients. Still needed are tail control
-- for the exponential and loss of memory at large times.
open OMA.S_arxiv_2508_08459 Matrix
theorem OMA.partial_1 (p : Bool → Bool → ℝ) (n : ℕ) (f : Config n → ℝ) (x : Config n) :
    (generator p n *ᵥ f) x = ∑ i : Fin n,
      flipRate p x i * (f (Function.update x i (!(x i))) - f x) := by
  simp only [mulVec, dotProduct, generator, of_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul, ite_mul, zero_mul, mul_sub]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Config n)))]
  simp

theorem OMA.partial_2 (p : Bool → Bool → ℝ) {k n m : ℕ} (h : n ≤ m)
    (f : Config n → ℝ) (g : Config m → ℝ)
    (hf : ∀ x y, (∀ i : Fin n, i.val < k → x i = y (i.castLE h)) → f x = g y)
    (d : ℕ) (hd : k + d ≤ n) (x : Config n) (y : Config m)
    (ha : ∀ i : Fin n, i.val < k + d → x i = y (i.castLE h)) :
    ((generator p n)^d *ᵥ f) x = ((generator p m)^d *ᵥ g) y := by
  induction d generalizing x y with
  | zero => simpa using hf x y (by simpa using ha)
  | succ d ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        OMA.partial_1, OMA.partial_1]
    have base := ih (by omega) x y (fun i hi => ha i (by omega))
    apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
    · intro j hj
      have hj' : n ≤ j.val := by
        by_contra! hh
        exact hj ⟨⟨j.val, hh⟩, rfl⟩
      have he := ih (by omega) x (Function.update y j (!(y j))) (by
        intro i hi
        rw [Function.update_of_ne (show i.castLE h ≠ j from by
          intro e; have := congrArg Fin.val e; simp at this; omega)]
        exact ha i (by omega))
      rw [← he, ← base, sub_self, mul_zero]
    · intro i
      have eq := ih (by omega) (Function.update x i (!(x i)))
          (Function.update y (i.castLE h) (!(y (i.castLE h)))) (by
        intro j hj
        by_cases e : j = i
        · subst j; simp [ha i (by omega)]
        · rw [Function.update_of_ne e, Function.update_of_ne ((Fin.castLE_injective h).ne e)]
          exact ha j (by omega))
      rw [eq, base]
      by_cases hi : i.val < k + d
      · have hr : rightNeighbor x i = rightNeighbor y (i.castLE h) := by
          unfold rightNeighbor
          rw [dif_pos (by omega), dif_pos (by simp; omega)]
          exact ha ⟨i.val + 1, by omega⟩ (by simp; omega)
        simp only [flipRate, hr, ha i (by omega)]
      · have he := ih (by omega) x (Function.update y (i.castLE h) (!(y (i.castLE h)))) (by
          intro j hj
          rw [Function.update_of_ne ((Fin.castLE_injective h).ne (show j ≠ i by
            intro e; subst j; omega))]
          exact ha j (by omega))
        rw [← he, ← base, sub_self, mul_zero, mul_zero]

