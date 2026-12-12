import OMAStatements.S_mo_285640
import Mathlib

-- Problem: mo-285640
-- Upstream: https://mathoverflow.net/questions/285640
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_285640
open OMA.S_mo_285640

def reversal : CharGroupIso archWeightGroup archWeightGroup where
  toFun := Int.neg
  invFun := Int.neg
  left_inv := Int.neg_neg
  right_inv := Int.neg_neg
  map_mul := by
    intro (x : ℤ) (y : ℤ)
    change -((x : ℤ) + y) = -x + -y
    omega

theorem preserves : PreservesInv archLEInv (idCharGroupIso archWeightGroup)
    reversal.toFun := fun x => Int.natAbs_neg x

theorem distinct : reversal.toFun ≠ fun x => x := by
  intro h
  have e : -(1 : ℤ) = 1 := congrFun h (1 : ℤ)
  omega

theorem classify (f : ℤ → ℤ) (add : ∀ x y, f (x + y) = f x + f y)
    (h : ∀ x, (f x).natAbs = x.natAbs) :
    (f = fun x => x) ∨ (f = Int.neg) := by
  have one := h 1
  by_cases e : f 1 = 1
  · left
    funext x
    have a := h x
    have b := h (x + 1)
    rw [add, e] at b
    omega
  · right
    funext x
    change f x = -x
    have a := h x
    have b := h (x + 1)
    rw [add] at b
    omega

end OMA.Aux_mo_285640

open OMA.S_mo_285640 OMA.Aux_mo_285640

theorem OMA.solution : type_of% @OMA.S_mo_285640.main := by
  refine ⟨?_, ⟨⟨reversal, preserves, distinct⟩, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro W A dec ψ I
    constructor
    · intro η
      constructor
      · rintro ⟨⟨g, l, r⟩, p⟩
        refine ⟨fun a => η (ψ.invFun a), ⟨fun a => ψ.toFun (g a), ?_, ?_⟩, ?_, ?_⟩
        · intro a
          simp only [l, ψ.right_inv]
        · intro a
          simp only [ψ.left_inv, r]
        · intro a
          rw [p, ψ.right_inv]
        · funext x
          simp only [ψ.left_inv]
      · rintro ⟨σ, ⟨g, l, r⟩, p, rfl⟩
        refine ⟨⟨fun a => ψ.invFun (g a), ?_, ?_⟩, fun x => p _⟩
        · intro x
          simp only [l, ψ.left_inv]
        · intro a
          simp only [ψ.right_inv, r]
    · constructor
      · intro unique a b hab
        let : DecidableEq A.Carrier := dec
        let s := Equiv.swap a b
        have p : ∀ x, I.eval (s x) = I.eval x := by
          intro x
          by_cases xa : x = a
          · subst x
            simpa [s] using hab.symm
          by_cases xb : x = b
          · subst x
            simpa [s] using hab
          rw [show s x = x from Equiv.swap_apply_of_ne_of_ne xa xb]
        have eq := unique (fun x => s (ψ.toFun x))
          ⟨fun y => ψ.invFun (s.symm y),
            fun x => by simp only [s.symm_apply_apply, ψ.left_inv],
            fun y => by simp only [ψ.right_inv, s.apply_symm_apply]⟩ (fun x => p _)
        have e : s (ψ.toFun (ψ.invFun a)) = ψ.toFun (ψ.invFun a) :=
          congrFun eq (ψ.invFun a)
        rw [ψ.right_inv, show s a = b from Equiv.swap_apply_left a b] at e
        exact e.symm
      · intro inj η _ p
        exact funext fun x => inj _ _ (p x)
  · intro η p
    exact classify η.toFun η.map_mul p
  · intro η p e
    rcases classify η.toFun η.map_mul p with h | h
    · exact h
    · rw [h] at e
      change -(1 : ℤ) = 1 at e
      omega
  · intro W A ψ I T sep
    have rigid (η : W.Carrier → A.Carrier) (p : PreservesInv I ψ η)
        (eq : ∀ t x, T t → η (W.mul (ψ.invFun t) x) = A.mul t (η x)) :
        η = ψ.toFun := by
      funext x
      apply sep
      intro t ht
      rw [← eq t x ht, p, ψ.map_mul, ψ.right_inv]
    refine ⟨rigid, ?_⟩
    intro η p mul agree
    apply rigid η p
    intro t x ht
    rw [mul, agree t ht]
  · intro S joint η compat
    funext x
    apply joint
    intro v
    rw [compat, S.compat]
  · exact ⟨reversal, fun _ => reversal, distinct, fun _ => preserves, fun _ _ => rfl⟩
