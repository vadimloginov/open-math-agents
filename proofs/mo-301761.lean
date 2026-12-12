import OMAStatements.S_mo_301761
import Mathlib

-- Problem: mo-301761
-- Upstream: https://mathoverflow.net/questions/301761
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_301761
open OMA.S_mo_301761

abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev V := {v : Fin 2 → ℚ // v ≠ 0}

def mat (A : G) : Matrix (Fin 2) (Fin 2) ℚ :=
  (Int.castRingHom ℚ).mapMatrix A.val

lemma mat_one : mat 1 = 1 := map_one (Int.castRingHom ℚ).mapMatrix

lemma mat_mul (A B : G) : mat (A * B) = mat A * mat B :=
  map_mul (Int.castRingHom ℚ).mapMatrix A.val B.val

def act (A : G) (v : V) : V :=
  ⟨(mat A).mulVec v.val, by
    intro h
    apply v.property
    have e := congrArg (mat A⁻¹).mulVec h
    rw [Matrix.mulVec_mulVec, ← mat_mul, inv_mul_cancel, mat_one,
      Matrix.one_mulVec, Matrix.mulVec_zero] at e
    exact e⟩

def onLine (A : G) : P1Q → P1Q :=
  Quotient.map (act A) (by
    intro u v h
    obtain ⟨c, hc, he⟩ := h
    refine ⟨c, hc, ?_⟩
    change (mat A).mulVec u.val = c • (mat A).mulVec v.val
    rw [he, Matrix.mulVec_smul])

lemma unit_act (x : P1Q) : onLine 1 x = x := by
  induction x using Quotient.inductionOn with
  | _ v =>
    change Quotient.mk ratProjSetoid (act 1 v) = _
    apply congrArg (Quotient.mk ratProjSetoid)
    apply Subtype.ext
    change (mat 1).mulVec v.val = v.val
    rw [mat_one, Matrix.one_mulVec]

lemma comp_act (A B : G) (x : P1Q) :
    onLine (A * B) x = onLine A (onLine B x) := by
  induction x using Quotient.inductionOn with
  | _ v =>
    change Quotient.mk ratProjSetoid (act (A * B) v) =
      Quotient.mk ratProjSetoid (act A (act B v))
    apply congrArg (Quotient.mk ratProjSetoid)
    apply Subtype.ext
    change (mat (A * B)).mulVec v.val = (mat A).mulVec ((mat B).mulVec v.val)
    rw [mat_mul, Matrix.mulVec_mulVec]

def phi : G →* Equiv.Perm P1Q where
  toFun A :=
    { toFun := onLine A
      invFun := onLine A⁻¹
      left_inv := fun x => by rw [← comp_act, inv_mul_cancel, unit_act]
      right_inv := fun x => by rw [← comp_act, mul_inv_cancel, unit_act] }
  map_one' := Equiv.ext unit_act
  map_mul' A B := Equiv.ext (comp_act A B)

lemma neg_act : phi (-1) = 1 := by
  apply Equiv.ext
  intro x
  induction x using Quotient.inductionOn with
  | _ v =>
    change Quotient.mk ratProjSetoid (act (-1) v) = Quotient.mk ratProjSetoid v
    apply Quotient.sound
    refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
    change (mat (-1)).mulVec v.val = (-1 : ℚ) • v.val
    have hn : mat (-1) = -mat 1 := map_neg (Int.castRingHom ℚ).mapMatrix (1 : G).val
    rw [hn, mat_one, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]

end OMA.Aux_mo_301761

open OMA.Aux_mo_301761 in
theorem OMA.solution : type_of% @OMA.S_mo_301761.main := by
  exact ⟨by decide, by decide, phi, neg_act, fun _ _ _ => rfl⟩
