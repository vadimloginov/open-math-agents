import OMAStatements.S_mo_93626
import Mathlib

-- ID: mo-93626
-- UTC: 2026-12-23T18:40:44Z
-- SHA: 84cc105c4af8b9637c8a2132cf4f6e8e5ba06f1a
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_93626.main := by
  intro F _ D leib
  have one : D 1 = 0 := by
    have h := leib 1 1
    simp only [one_mul, mul_one] at h
    linear_combination -h
  have shift (a b x : F) :
      OMA.S_mo_93626.miura D a b = OMA.S_mo_93626.miura D (a+x) (b-x) ↔
      D x = x^2 - (b-a)*x := by
    simp only [OMA.S_mo_93626.miura, Prod.mk.injEq, map_sub]
    constructor
    · rintro ⟨_, h⟩
      linear_combination -h
    · intro h
      constructor
      · ring
      · linear_combination -h
  have aux (a b x u : F) (hu : x*u = 1) :
      D x = x^2 - (b-a)*x ↔ D u = (b-a)*u - 1 := by
    have h := leib x u
    rw [hu, one] at h
    have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one hu
    have hv : u ≠ 0 := right_ne_zero_of_mul_eq_one hu
    constructor
    · intro e
      apply mul_left_cancel₀ hx
      linear_combination -h - u * e - x * hu
    · intro e
      apply mul_right_cancel₀ hv
      linear_combination -h - x * e - x * hu
  constructor
  · intro a b c d
    constructor
    · intro h
      have s : a+b = c+d := neg_injective (congrArg Prod.fst h)
      by_cases hc : c = a
      · exact Or.inl ⟨hc, by linear_combination -s - hc⟩
      let x := c-a
      have hx : x ≠ 0 := sub_ne_zero.mpr hc
      have ec : c = a+x := by dsimp [x]; ring
      have ed : d = b-x := by dsimp [x]; linear_combination -s
      refine Or.inr ⟨x⁻¹, inv_ne_zero hx, ?_, by rw [inv_inv]; exact ec,
        by rw [inv_inv]; exact ed⟩
      apply (aux a b x _ (mul_inv_cancel₀ hx)).mp
      apply (shift a b x).mp
      rwa [← ec, ← ed]
    · rintro (⟨rfl, rfl⟩ | ⟨u, hu, e, rfl, rfl⟩)
      · rfl
      exact (shift _ _ _).mpr ((aux a b _ u (inv_mul_cancel₀ hu)).mpr e)
  · intro t ht dt a b c d _ db _ dd
    simp only [OMA.S_mo_93626.miura, Prod.mk.injEq, neg_inj, leib, db, dd, dt]
    constructor
    · rintro ⟨s, h⟩
      have e : a+b = c+d := mul_right_cancel₀ ht (by simpa only [add_mul] using s)
      have p : (c-a)*(c-b+1) = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 ht)
        linear_combination h - (c+1)*t^2 * e
      rcases mul_eq_zero.mp p with q | q
      · left
        constructor
        · linear_combination q
        · linear_combination -e - q
      · right
        constructor
        · linear_combination q
        · linear_combination -e - q
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring
