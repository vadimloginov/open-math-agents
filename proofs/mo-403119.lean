import OMAStatements.S_mo_403119
import Mathlib

-- Problem: mo-403119
-- Upstream: https://mathoverflow.net/questions/403119
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_403119

variable {A : Type} [AddCommGroup A] {f : A → Circle}

lemma atZero (h : ∀ x y, f (x + y) = f x * f y) : f 0 = 1 := by
  apply mul_left_cancel (a := f 0)
  rw [← h, zero_add, mul_one]

lemma atNeg (h : ∀ x y, f (x + y) = f x * f y) (x : A) : f (-x) = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h, neg_add_cancel, atZero h]

lemma recover [Fintype A] {k : ℕ} (hk : Fintype.card A = 2 * k + 1)
    (h : ∀ x y, f (x + y) = f x * f y) (x : A) : (f x ^ 2) ^ (k + 1) = f x := by
  have hp (n : ℕ) : f x ^ n = f (n • x) := by
    induction n with
    | zero => simp [atZero h]
    | succ n ih => rw [pow_succ, ih, succ_nsmul, h]
  rw [← pow_mul, show 2 * (k + 1) = Fintype.card A + 1 by omega, pow_succ,
    hp, card_nsmul_eq_zero, atZero h, one_mul]

end OMA.Aux_mo_403119

open OMA.S_mo_403119 OMA.Aux_mo_403119

theorem OMA.solution : type_of% @OMA.S_mo_403119.main := by
  intro A _ _ b hb
  have expand (q : A → Circle) (hq : IsQuadRefinement b q) (x y : A) :
      q (x + y) = b x y * q x * q y := by
    rw [← hq.2.2 x y]
    rw [mul_right_comm _ (q y)⁻¹ (q x), inv_mul_cancel_right, inv_mul_cancel_right]
  have ratio (p q : A → Circle) (hp : IsQuadRefinement b p) (hq : IsQuadRefinement b q) :
      (∀ x y, p (x + y) * (q (x + y))⁻¹ = p x * (q x)⁻¹ * (p y * (q y)⁻¹)) ∧
      (∀ x, (p x * (q x)⁻¹) ^ 2 = 1) := by
    let f := fun x => p x * (q x)⁻¹
    have hf : ∀ x y, f (x + y) = f x * f y := by
      intro x y
      unfold f
      rw [expand p hp, expand q hq]
      rw [mul_assoc (b x y) (p x), mul_assoc (b x y) (q x), mul_inv, mul_mul_mul_comm (b x y),
        mul_inv_cancel, one_mul, mul_inv, mul_mul_mul_comm]
    refine ⟨hf, fun x => ?_⟩
    have he : f (-x) = f x := by simp only [f, hp.2.1, hq.2.1]
    change f x ^ 2 = 1
    rw [sq]
    have e := hf (-x) x
    rw [neg_add_cancel, atZero hf, he] at e
    exact e.symm
  refine ⟨ratio, ?_, ?_⟩
  · intro q χ hq hc hs
    refine ⟨by simp [hq.1, atZero hc], ?_, ?_⟩
    · intro x
      simp only [hq.2.1, atNeg hc]
      rw [← eq_inv_of_mul_eq_one_left (show χ x * χ x = 1 by rw [← sq, hs])]
    · intro x y
      simp only [hc, expand q hq]
      rw [mul_assoc (b x y), mul_assoc (b x y), mul_mul_mul_comm (q x),
        ← mul_assoc, mul_right_comm _ (q y * χ y), mul_inv_cancel_right, mul_inv_cancel_right]
  · rintro ⟨k, hk⟩
    have h (y : A) : ∀ x z, b (x + z) y = b x y * b z y := fun x z => hb.1 x z y
    have hr (x y z : A) : b x (y + z) = b x y * b x z := by
      rw [hb.2 x, hb.1, hb.2 y x, hb.2 z x]
    let q := fun x => b x x ^ (k + 1)
    have hq : IsQuadRefinement b q := by
      refine ⟨by simp [q, atZero (hr 0)], ?_, ?_⟩
      · intro x
        unfold q
        rw [atNeg (f := fun z => b z (-x)) (h (-x)), atNeg (hr x), inv_inv]
      · intro x y
        unfold q
        rw [hb.1, hr, hr, hb.2 y x,
          show b x x * b x y * (b x y * b y y) = b x y ^ 2 * (b x x * b y y) by
            rw [sq]; ac_rfl,
          mul_pow, recover (f := fun z => b z y) hk (h y) x, mul_pow]
        rw [← mul_assoc, mul_right_comm _ (b y y ^ (k + 1)), mul_inv_cancel_right, mul_inv_cancel_right]
    refine ⟨q, hq, fun p hp => ?_⟩
    funext x
    obtain ⟨hm, hs⟩ := ratio p q hp hq
    have e := recover (f := fun a => p a * (q a)⁻¹) hk hm x
    rw [hs, one_pow] at e
    exact mul_inv_eq_one.mp e.symm
