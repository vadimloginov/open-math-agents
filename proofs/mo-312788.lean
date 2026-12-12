import OMAStatements.S_mo_312788
import Mathlib

-- Problem: mo-312788
-- Upstream: https://mathoverflow.net/questions/312788
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_312788

def pair : (ℤ × ℤ) →+ (ℤ × ℤ) →+ ℤ where
  toFun x := {
    toFun := fun y => x.1 * y.2 + x.2 * y.1
    map_zero' := by simp
    map_add' := by intros; simp; ring }
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; ring

lemma pair_apply (x y : ℤ × ℤ) : pair x y = x.1 * y.2 + x.2 * y.1 := rfl

end OMA.Aux_mo_312788

open OMA.Aux_mo_312788

theorem OMA.solution : type_of% @OMA.S_mo_312788.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C D E _ _ _ _ _ f g h i a b c d e j k l m n o p hf hg ha hb he hl hm hn P
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨t, ht, _⟩
      refine ⟨j x t + p t t, ?_⟩
      dsimp only [P]
      rw [map_add, he, hn x _ (hg x), ht]
      simp only [two_smul, map_add, AddMonoidHom.add_apply]
      abel
    · rintro x y ⟨t, ht, _⟩
      refine ⟨-(2 • l x y), e y x + e y y + o t y + n y t + n y (g y), ?_⟩
      simp only [P, two_smul, map_add, map_neg, AddMonoidHom.add_apply, hl, ht]
      abel
    · rintro x z ⟨t, ht, ht0⟩
      refine ⟨a z x + b x z + a z (f z) + m z (g x), c z t, ?_⟩
      simp only [P, map_add, AddMonoidHom.add_apply, ha, hb, hm z t ht0, hf,
        map_zero, add_zero, ht, two_smul]
      abel
    · rintro x ⟨t, ht, _⟩
      exact ⟨n x t, by simp [P, ht]⟩
    · intro x y hx hy
      simp only [P, map_add, AddMonoidHom.add_apply, hl, hx, hy, map_zero,
        AddMonoidHom.zero_apply, two_smul]
      abel
  · intro A B C _ _ _ f g a b v u hv hu hw x hx q
    obtain ⟨c, d, hd⟩ := hw x hx
    obtain ⟨t, ht⟩ := hx
    obtain ⟨s, rfl⟩ := hu
    have H : q = 2 * ((v d + v (a x s) + v (b x t) : ℤ) : ZMod 4) := by
      dsimp only [q]
      rw [sub_eq_iff_eq_add.mp hd, ht]
      simp only [two_smul, map_add, hv, Int.cast_add, Int.cast_zero]
      ring
    rw [H]
    generalize ((v d + v (a x s) + v (b x t) : ℤ) : ZMod 4) = r
    revert r
    decide
  · refine ⟨ℤ, ℤ × ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, 0, 0, 0, 0, 0, 0, 0, 0, pair, 0, 0, 0, 0, 0, 0, 0,
      AddMonoidHom.id ℤ, ?_⟩
    simp only [AddMonoidHom.zero_apply, AddMonoidHom.id_apply, map_zero, sub_zero,
      add_zero, neg_zero, implies_true, true_and]
    refine ⟨?_, ?_, (1, 0), (0, 1), by decide⟩
    · intro x y
      simp only [pair_apply]
      ring
    · intro x
      rw [pair_apply, mul_comm x.2, ← two_mul, Int.cast_mul, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_mul]
  · refine ⟨ℤ, ℤ, inferInstance, inferInstance, AddMonoidHom.mul, AddMonoidHom.id ℤ,
      1, 1, ?_, by decide, by decide⟩
    intro x
    change ((x * x : ℤ) : ZMod 2) = ((x * 1 : ℤ) : ZMod 2)
    rw [mul_one, Int.cast_mul]
    exact (by decide : ∀ r : ZMod 2, r * r = r) _
  · refine ⟨ℤ, ℤ, ℤ, ℤ, ℤ, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, 0, 2 • AddMonoidHom.id ℤ, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, AddMonoidHom.mul, AddMonoidHom.mul, 0, AddMonoidHom.id ℤ, ?_⟩
    refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, by simp, by simp,
      by simp, by simp, 1, ⟨1, by decide⟩, by decide⟩
    intro x y
    simp [two_smul]
    ring
