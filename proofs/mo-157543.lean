import OMAStatements.S_mo_157543
import Mathlib

-- Problem: mo-157543
-- Upstream: https://mathoverflow.net/questions/157543
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_157543

namespace OMA.Aux_mo_157543

local instance groupOf (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add a)
  neg_add_cancel a := (A.add_comm _ _).trans (A.add_neg_cancel a)
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)

def trivialQ : Quandle where
  Carrier := Bool
  act x _ := x
  invAct x _ := x
  idem _ := rfl
  right_inv _ _ := rfl
  left_inv _ _ := rfl
  self_distrib _ _ _ := rfl

def coeff : AbGroup where
  Carrier := ℤ
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel

def weight (x y z : Bool) : ℤ :=
  if x = y ∨ y = z then 0 else 1

lemma vanishes (φ : Bool → Bool → ℤ) (x y z : Bool) :
    coboundary2 trivialQ coeff φ x y z = coeff.zero := by
  change (φ x z + -φ x z) + (-φ x y + φ x y) = (0 : ℤ)
  simp

end OMA.Aux_mo_157543

open OMA.Aux_mo_157543

theorem OMA.solution : type_of% @OMA.S_mo_157543.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q A φ h
    let _ := groupOf A
    have ha : A.add = (· + ·) := rfl
    have hn : A.neg = Neg.neg := rfl
    have hz : A.zero = 0 := rfl
    constructor
    · intro x y
      simp [coboundary2, Q.idem, h, ha, hn, hz]
    · intro x y
      simp [coboundary2, Q.idem, ha, hn, hz]
      abel
    · intro p q r s
      simp only [coboundary2, ha, hn, Q.self_distrib p q r,
        Q.self_distrib p q s, Q.self_distrib p r s, Q.self_distrib q r s]
      abel
  · intro Q A θ h
    refine ⟨?_, ?_, ?_⟩
    · intro p q r s rest
      simp only [boltzmannWeight, if_true, ← A.add_assoc, h.cocycle p q r s]
    · intro x y sgn rest
      have hn : A.neg A.zero = A.zero :=
        (A.zero_add _).symm.trans (A.add_neg_cancel _)
      cases sgn <;> simp [boltzmannWeight, h.degen_left, h.degen_right, hn, A.zero_add]
    · intro pts hne
      cases pts with
      | nil => exact (hne rfl).elim
      | cons => exact Nat.succ_pos _
  · refine ⟨trivialQ, coeff, weight, [(false, true, false, true)], ?_, ?_, ?_, ?_⟩
    · constructor
      · intro x y
        change weight x x y = 0
        exact if_pos (Or.inl rfl)
      · intro x y
        change weight x y y = 0
        exact if_pos (Or.inr rfl)
      · intro p q r s
        rfl
    · change (1 : ℤ) + 0 ≠ 0
      decide
    · intro φ _
      change coeff.add (coboundary2 trivialQ coeff φ false true false) coeff.zero = coeff.zero
      exact (congrArg (fun t => coeff.add t coeff.zero) (vanishes φ false true false)).trans (coeff.zero_add _)
    · rintro ⟨φ, _, he⟩
      have bad := (vanishes φ false true false).symm.trans (he false true false)
      exact (by decide : (0 : ℤ) ≠ 1) bad
