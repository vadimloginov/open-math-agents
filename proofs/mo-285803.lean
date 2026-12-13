import OMAStatements.S_mo_285803
import Mathlib

-- Problem: mo-285803
-- Upstream: https://mathoverflow.net/questions/285803
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_285803
open OMA.S_mo_285803

def ints : RMod Int := (baseEndOperad Int).carrier 1

def exampleAlg : DGAlg Int where
  even := ints
  odd := ints
  one := (1 : Int)
  mulEE := fun (x y : Int) => x * y
  mulEO := fun (x y : Int) => x * y
  mulOE := fun (x y : Int) => x * y
  mulOO := fun _ _ => (0 : Int)
  dE := fun _ => (0 : Int)
  dO := fun _ => (0 : Int)
  mulEE_assoc := Int.mul_assoc
  mulEO_assoc := Int.mul_assoc
  mulOE_assoc := Int.mul_assoc
  mulOO_assoc_L := by intros; rfl
  mulOO_assoc_R := by simp [ints, baseEndOperad]
  one_mulE := Int.one_mul
  one_mulO := Int.one_mul
  mulE_one := Int.mul_one
  mulO_one := Int.mul_one
  dE_lin := by simp [IsRLinear, ints, baseEndOperad]
  dO_lin := by simp [IsRLinear, ints, baseEndOperad]
  d_sq_E := by intros; rfl
  d_sq_O := by intros; rfl
  mulEE_add_L := Int.add_mul
  mulEE_add_R := Int.mul_add
  mulOO_add_L := by intros; rfl
  mulOO_add_R := by intros; rfl
  mulEO_add_L := Int.add_mul
  mulEO_add_R := Int.mul_add
  mulOE_add_L := Int.add_mul
  mulOE_add_R := Int.mul_add
  d_leibniz_EE := by simp [ints, baseEndOperad]
  d_leibniz_EO := by simp [ints, baseEndOperad]
  d_leibniz_OE := by simp [ints, baseEndOperad]
  d_leibniz_OO := by simp [ints, baseEndOperad]

lemma swap {R : Type} [CommRing R] (M : RMod R) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc c, M.add_assoc]

end OMA.Aux_mo_285803

open OMA.S_mo_285803 OMA.Aux_mo_285803

theorem OMA.solution : type_of% @OMA.S_mo_285803.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ O h
    exact ⟨O.counit_lin, O.counit_id, @h⟩
  · intro R _ O E F α β ha hb n μ f g fa fs ga gs
    constructor
    · apply O.delta_counit_right μ (fun x => f (α x))
      · intro x y
        exact (congrArg f ((ha.1 n).1 x y)).trans (fa _ _)
      · intro r x
        exact (congrArg f ((ha.1 n).2 r x)).trans (fs _ _)
    · apply O.delta_counit_left μ (fun x => g (β x))
      · intro x y
        exact (congrArg g ((hb.1 n).1 x y)).trans (ga _ _)
      · intro r x
        exact (congrArg g ((hb.1 n).2 r x)).trans (gs _ _)
  · intro ε ha hm h
    let x : Mat2 := ⟨0,1,0,0⟩
    let y : Mat2 := ⟨0,0,1,0⟩
    have e : ε mat2One = ε x * ε y + ε y * ε x :=
      (ha (mat2Mul x y) (mat2Mul y x)).trans (congrArg₂ (· + ·) (hm x y) (hm y x))
    rw [mul_comm (ε y)] at e
    omega
  · intro R _ A x y hx hy h
    unfold IsMC at *
    rw [A.dO_lin.1, A.mulOO_add_L, A.mulOO_add_R, A.mulOO_add_R,
      A.even.add_comm (A.mulOO y x), swap A.even (A.mulOO x x),
      h, A.even.add_zero, swap, hx, hy, A.even.add_zero]
  · exact ⟨exampleAlg, (1 : Int), (2 : Int), by change (1 : Int) ≠ 0; decide,
      by change (2 : Int) ≠ 0; decide, by change (3 : Int) ≠ 0; decide,
      rfl, rfl, rfl, rfl⟩
