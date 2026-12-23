import OMAStatements.S_two_ququint_maximal_stabilizer_entropy
import Mathlib
-- ID: two-ququint-maximal-stabilizer-entropy
-- UTC: 2026-12-23T18:20:37Z
-- SHA: 02f2d5eac0c8e4fe666446999ded332a2567421b
-- Model: GPT-6
-- The gap to 49/625 remains for intermediate fourth moments.
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset
open scoped ComplexConjugate

set_option maxHeartbeats 1500000 in
theorem OMA.partial_1 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    1 / 13 + 13 / 12 * ((∑ x, ‖ψ x‖ ^ 4) - 1 / 13) ^ 2 ≤ purity ψ := by
  classical
  have hc : Fintype.card F2 = 25 := by simp [F2, ZMod.card]
  have hw : IsPrimitiveRoot ω 5 := by
    simpa [ω] using Complex.isPrimitiveRoot_exp 5 (by decide)
  let χ := fun (v x : F2) => ω ^ (dot v x).val
  have hadd (v w x : F2) : χ (v+w) x = χ v x * χ w x := by
    have d : dot (v+w) x = dot v x + dot w x := by
      simp [dot, add_mul, sum_add_distrib]
    unfold χ
    rw [d, ZMod.val_add, ← pow_add]
    simpa only [← hw.eq_orderOf] using pow_mod_orderOf ω ((dot v x).val + (dot w x).val)
  have hu (v x : F2) : χ v x * conj (χ v x) = 1 := by
    rw [Complex.mul_conj']
    simp [χ, norm_pow, hw.norm'_eq_one (by decide)]
  have orth (x y : F2) : (∑ v, χ v x * conj (χ v y)) = if x = y then 25 else 0 := by
    split_ifs with h
    · subst y
      simp [hu, hc]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    let w : F2 := Pi.single i 1
    have dw (z : F2) : dot w z = z i := by
      simp [dot, w, Pi.single_apply, ite_mul]
    have ne : χ w x * conj (χ w y) ≠ 1 := by
      intro he
      have he' : χ w x = χ w y := by
        calc
          _ = χ w x * (χ w y * conj (χ w y)) := by rw [hu, mul_one]
          _ = χ w x * conj (χ w y) * χ w y := by ring
          _ = _ := by rw [he, one_mul]
      simp only [χ, dw] at he'
      exact hi (ZMod.val_injective 5 (hw.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) he'))
    let S := ∑ v, χ v x * conj (χ v y)
    have he : χ w x * conj (χ w y) * S = S := by
      unfold S
      rw [mul_sum]
      apply Fintype.sum_equiv (Equiv.addRight w)
      intro v
      change _ = χ (v+w) x * conj (χ (v+w) y)
      simp only [hadd, map_mul]
      ring
    exact (mul_eq_zero.mp (show (χ w x * conj (χ w y) - 1) * S = 0 by
      rw [sub_mul, he, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr ne)
  have parse (f : F2 → ℂ) :
      ∑ v, ‖∑ x, f x * χ v x‖ ^ 2 = 25 * ∑ x, ‖f x‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    simp only [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    rw [sum_eq_single x]
    · simp_rw [show ∀ v, f x * χ v x * (conj (f x) * conj (χ v x)) =
          f x * conj (f x) * (χ v x * conj (χ v x)) from fun v => by ring, hu]
      simp [hc, mul_comm]
    · intro y _ hy
      simp_rw [show ∀ v, f y * χ v y * (conj (f x) * conj (χ v x)) =
          f y * conj (f x) * (χ v y * conj (χ v x)) from fun v => by ring]
      rw [← mul_sum, orth, if_neg hy, mul_zero]
    · simp
  let A (u v : F2) := ‖∑ x : F2, star (ψ (x + u)) * χ v x * ψ x‖ ^ 2
  have row (u : F2) : ∑ v, A u v = 25 * ∑ x, ‖ψ (x+u)‖ ^ 2 * ‖ψ x‖ ^ 2 := by
    have e := parse (fun x => star (ψ (x+u)) * ψ x)
    simp only [norm_mul, norm_star, mul_pow] at e
    simpa only [A, mul_right_comm (star _) (ψ _) (χ _ _)] using e
  have total : ∑ u, ∑ v, A u v = 25 := by
    simp_rw [row]
    rw [← mul_sum, sum_comm]
    have shift (x : F2) : ∑ u, ‖ψ (x+u)‖ ^ 2 = 1 :=
      (Fintype.sum_equiv (Equiv.addLeft x) _ (fun t => ‖ψ t‖ ^ 2) (fun _ => rfl)).trans hn
    simp_rw [← sum_mul, shift, one_mul]
    rw [show ∑ x, ‖ψ x‖ ^ 2 = 1 from hn, mul_one]
  have zero : A 0 0 = 1 := by
    have e : (∑ x, star (ψ x) * ψ x) = (1 : ℂ) := by
      simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one,
        ← Complex.conj_mul', Complex.star_def] using congrArg Complex.ofReal
          (show ∑ x, ‖ψ x‖ ^ 2 = 1 from hn)
    simp only [Complex.star_def] at e
    simp [A, χ, dot, e]
  let s := ∑ x, ‖ψ x‖ ^ 4
  have zrow : ∑ v, A 0 v = 25 * s := by
    rw [row]
    simp only [s, add_zero, ← pow_add]
  let T := (univ : Finset F2).erase 0
  have ct : T.card = 24 := by simp [T, card_erase_of_mem, hc]
  have cs (f : F2 → ℝ) : (∑ x ∈ T, f x) ^ 2 ≤ 24 * ∑ x ∈ T, f x ^ 2 := by
    simpa [ct] using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) f
  have h1 := cs (A 0)
  rw [show T = univ.erase 0 from rfl, sum_erase_eq_sub (mem_univ _),
    sum_erase_eq_sub (mem_univ _), zrow, zero] at h1
  have h2 := cs (fun u => ∑ v, A u v)
  have h3 := sum_le_sum (s := T) (fun u _ => show (∑ v, A u v) ^ 2 ≤ 25 * ∑ v, A u v ^ 2 by
    simpa [hc] using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) (A u))
  rw [← mul_sum] at h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  rw [show T = univ.erase 0 from rfl, sum_erase_eq_sub (mem_univ _),
    sum_erase_eq_sub (mem_univ _), total, zrow] at h4
  change 1 / 13 + 13 / 12 * (s - 1 / 13) ^ 2 ≤ _
  have ep : purity ψ = 1 / 25 * ∑ u, ∑ v, A u v ^ 2 := by
    simp only [purity, A, χ, ← pow_mul]
  rw [ep]
  linarith only [h1,h4]

theorem OMA.partial_2 (ψ : F2 → ℂ) (hn : IsNormalized ψ)
    (hs : (∑ x, ‖ψ x‖ ^ 4) ≤ 1 / 25 ∨ 37 / 325 ≤ ∑ x, ‖ψ x‖ ^ 4) :
    49 / 625 ≤ purity ψ := by
  apply le_trans _ (OMA.partial_1 ψ hn)
  generalize (∑ x, ‖ψ x‖ ^ 4) = t at hs ⊢
  rcases hs with h | h
  · linarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 37 / 325 - t by linarith)]
  · linarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ t - 1 / 25 by linarith)]
