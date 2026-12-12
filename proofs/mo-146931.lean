import OMAStatements.S_mo_146931
import Mathlib

-- Problem: mo-146931
-- Upstream: https://mathoverflow.net/questions/146931
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial
namespace OMA.Aux_mo_146931

variable {n : ℕ}
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℚ

lemma divides (i j : Fin n) (f : P n) :
    X i - X j ∣ f - rename (Equiv.swap i j) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p k hp =>
    have hk : (X i - X j : P n) ∣ X k - X (Equiv.swap i j k) := by
      by_cases h : k = i
      · subst k
        simp
      by_cases g : k = j
      · subst k
        rw [Equiv.swap_apply_right, ← neg_sub (X i : P n) (X j)]
        exact ⟨-1, by ring⟩
      simp [Equiv.swap_apply_of_ne_of_ne h g]
    rw [map_mul, rename_X]
    convert dvd_add (dvd_mul_of_dvd_left hp (X k))
      (dvd_mul_of_dvd_right hk (rename (Equiv.swap i j) p)) using 1
    ring

lemma invariant {a : P n} (s : P n →ₐ[ℚ] P n) (D : P n → P n)
    (ha : a ≠ 0) (sa : s a = -a) (ss : ∀ f, s (s f) = f)
    (hd : ∀ f, a * D f = f - s f) (f : P n) : s (D f) = D f := by
  have h := congrArg s (hd f)
  rw [map_mul, sa, map_sub, ss, neg_mul] at h
  apply mul_left_cancel₀ ha
  rw [hd, ← neg_inj, h, neg_sub]

lemma triple {a b c : P n} (s t : P n →ₐ[ℚ] P n) (D E : P n → P n)
    (hc : c = a + b) (sb : s b = c) (ta : t a = c) (sc : s c = b)
    (hd : ∀ f, a * D f = f - s f) (he : ∀ f, b * E f = f - t f)
    (inv : ∀ f, s (D f) = D f) (f : P n) :
    a * b * c * D (E (D f)) =
      f - s f - t f + t (s f) + s (t f) - s (t (s f)) := by
  have h := congrArg s (he (D f))
  rw [map_mul, sb, map_sub, inv] at h
  have g := congrArg t (hd f)
  rw [map_mul, ta, map_sub] at g
  have l := congrArg s g
  rw [map_mul, sc, map_sub] at l
  linear_combination b * c * hd (E (D f)) + c * he (D f) - b * h +
    D f * hc + hd f - g + l

end OMA.Aux_mo_146931
open OMA.Aux_mo_146931

theorem OMA.solution : type_of% @OMA.S_mo_146931.main := by
  intro n
  choose D hD using @divides n
  have hd := fun i j f => (hD i j f).symm
  have ne (i j : Fin n) (h : i ≠ j) : (X i - X j : P n) ≠ 0 :=
    sub_ne_zero.mpr (X_injective.ne h)
  have inv (i j : Fin n) (h : i ≠ j) :
      ∀ f, rename (Equiv.swap i j) (D i j f) = D i j f := by
    apply invariant _ _ (ne i j h) _ _ (hd i j)
    · simp
    · intro f
      rw [rename_rename, show Equiv.swap i j ∘ Equiv.swap i j = id by
        funext x; simp, rename_id_apply]
  refine ⟨D, fun i j _ => hd i j, ?_, ?_, ?_⟩
  · intro i j h f
    apply mul_left_cancel₀ (ne i j h)
    rw [hd, inv i j h, sub_self, mul_zero]
  · intro i j h f g
    apply mul_left_cancel₀ (ne i j h)
    rw [hd, map_mul]
    symm
    linear_combination g * hd i j f + rename (Equiv.swap i j) f * hd i j g
  · intro i j k hij hjk hik f
    have braid : rename (Equiv.swap i j) (rename (Equiv.swap j k)
        (rename (Equiv.swap i j) f)) = rename (Equiv.swap j k)
        (rename (Equiv.swap i j) (rename (Equiv.swap j k) f)) := by
      simp only [rename_rename]
      congr 2
      funext x
      by_cases xi : x = i
      · subst x
        simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
          Equiv.swap_apply_of_ne_of_ne hij hik]
      by_cases xj : x = j
      · subst x
        simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
          Equiv.swap_apply_of_ne_of_ne hij hik]
      by_cases xk : x = k
      · subst x
        simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm,
          Equiv.swap_apply_of_ne_of_ne hij hik]
      simp [Equiv.swap_apply_of_ne_of_ne xi xj, Equiv.swap_apply_of_ne_of_ne xj xk]
    have sb : rename (Equiv.swap i j) (X j - X k : P n) = X i - X k := by
      simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    have ta : rename (Equiv.swap j k) (X i - X j : P n) = X i - X k := by
      simp [Equiv.swap_apply_of_ne_of_ne hij hik]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (ne i j hij) (ne j k hjk)) (ne i k hik))
    rw [triple _ _ _ _ (by ring) sb ta
      (by simp [Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm])
      (hd i j) (hd j k) (inv i j hij), mul_comm (X i - X j) (X j - X k),
      triple _ _ _ _ (by ring) ta sb (by simp [Equiv.swap_apply_of_ne_of_ne hij hik])
      (hd j k) (hd i j) (inv j k hjk), braid]
    ring
